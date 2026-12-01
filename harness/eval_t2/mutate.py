#!/usr/bin/env python3
"""Sensitivity check of the T2 evaluation harness: apply ONE small semantic mutation to a COPY of trusted_t2 (never to trusted_t2 itself),
rebuild the copy (and eval_t2's CL_EvalLemmas against it), run the HOL side on the committed golden data for the functions that should notice,
and report how many cases do.   usage: mutate.py [N ...]   (mutation numbers; default all)"""
import subprocess, shutil, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, "../.."))
M = [  # (theory, old, new, functions expected to notice (golden file names), coremap entry exercised)
 ("CLT_Kernel_ExprOps", "(if i >= c then CL_Expr_bvar (i + amount) else CL_Expr_bvar i)", "(if i > c then CL_Expr_bvar (i + amount) else CL_Expr_bvar i)", "CL_Expr_liftLooseBVars"),
 ("CLT_Kernel_ExprOps", "(if i = d then v else if i > d then CL_Expr_bvar (i - 1)", "(if i = d then v else if i > d then CL_Expr_bvar i", "CL_Expr_instantiate1"),
 ("CLT_Kernel_ExprOps", "CL_Expr_stripPis 0 e = SOME ([], e)", "CL_Expr_stripPis 0 e = SOME ([], CL_Expr_bvar 0)", "CL_Expr_stripPis"),
 ("CLT_Kernel_ExprOps", "CL_Expr_getAppArgs f ++ [a]", "[a] ++ CL_Expr_getAppArgs f", "CL_Expr_getAppArgs"),
 ("CLT_Kernel_CoreDefs", "CL_Expr_bvar j => i = j", "CL_Expr_bvar j => i <= j", "CL_Expr_hasLooseBVarB"),
 ("CLT_Kernel_Level", "CL_Level_eval phi (CL_Level_max l r) = MAX (CL_Level_eval phi l)", "CL_Level_eval phi (CL_Level_max l r) = MIN (CL_Level_eval phi l)", "CL_Level_eval"),
 ("CLT_Kernel_Level", "CL_Level_succ (CL_Level_combining l r)", "CL_Level_succ (CL_Level_max l r)", "CL_Level_combining"),
 ("CLT_Kernel_Level", "(CL_Level_isNeverZero (CL_Level_imax _ r) <=> CL_Level_isNeverZero r)", "(CL_Level_isNeverZero (CL_Level_imax _ r) <=> T)", "CL_Level_isNeverZero"),
 ("CLT_Kernel_Expr", "CL_satSucc n = (n2w (MIN (n + 1) CL_satRange)", "CL_satSucc n = (n2w (MAX (n + 1) CL_satRange)", "CL_satSucc"),
 ("CLT_Kernel_Expr", "else x - 1w", "else x", "CL_satPred"),
 ("CLT_Kernel_Expr", "f * 2w", "f * 4w", "CL_packData"),
 ("CLT_Kernel_Expr", "CL_hash32 (w:word64) = word_mod w 4294967296w", "CL_hash32 (w:word64) = word_mod w 4294967295w", "CL_hash32"),
 ("CLT_Kernel_Expr", "word_mod (word_div w 65536w) 32768w", "word_mod (word_div w 65536w) 32767w", "CL_bvarOfData"),
 ("CLT_Kernel_Expr", "(CL_satPred (CL_bvarOfData (CL_Expr_data b)))", "(CL_bvarOfData (CL_Expr_data b))", "CL_Expr_data"),
 ("CLT_Kernel_Name", "CL_mixHash 2w", "CL_mixHash 3w", "CL_Name_hashData"),
 ("CLT_Kernel_MixHash", "3432918353w", "3432918352w", "CL_mixHash32"),
 ("CLT_Kernel_Env", "if i < tbl.numFields then", "if i <= tbl.numFields then", "CL_Env_findProjQ"),
 ("CLT_Kernel_Env", "FIND (\\x. CL_ConstantInfo_name x = n) env.consts", "FIND (\\x. ~(CL_ConstantInfo_name x = n)) env.consts", "CL_Env_findQ"),
 ("CLT_Kernel_CoreDefs", "(a - b)", "(b - a)", "CL_natOpResult"),
 ("CLT_Kernel_CoreDefs", "(a ** b)", "(a * b)", "CL_natOpResult"),
 ("CLT_Prelude", "CL_Nat_shiftRight n m DIV 2", "CL_Nat_shiftRight n m DIV 3", "CL_natOpResult"),
 ("CLT_Prelude", "CL_Nat_xor = CL_Nat_bitwise (\\a b. a <> b)", "CL_Nat_xor = CL_Nat_bitwise (\\a b. a \\/ b)", "CL_natOpResult"),
 ("CLT_Prelude", "if word_ls x y then y else x", "if word_ls x y then x else y", "CL_mix32,CL_Expr_data"),
 ("CLT_Prelude", "CL_Option_getD (oEL i as) fallback", "CL_Option_getD (oEL (i + 1) as) fallback", "CL_Term_lv,CL_ProjTable_entry"),
 ("CLT_Term_Const", "FOLDR (\\x x1. MAX x x1) 0 us", "FOLDR (\\x x1. MIN x x1) 0 us", "CL_Term_levMax"),
 ("CLT_Kernel_CoreDefs", "(COUNT_LIST nF)", "(COUNT_LIST (nF + 1))", "CL_etaProjs"),
 ("CLT_Kernel_CoreDefs", "CL_Literal_natVal k)", "CL_Literal_natVal (k + 1))", "CL_natLitToConstructor"),
 ("CLT_Kernel_ExprOps", "(if idx = d then CL_Expr_bvar k else", "(if idx = d then CL_Expr_bvar (k + 1) else", "CL_Expr_abstract1"),
]
def run(i):
    th, old, new, fns = M[i]
    d = "/tmp/mutT2_%d" % i
    shutil.rmtree(d, ignore_errors=True); os.makedirs(d + "/harness"); os.makedirs(d + "/docs")
    shutil.copytree(os.path.join(ROOT, "trusted_t2"), d + "/trusted_t2", symlinks=True)
    shutil.copytree(os.path.join(ROOT, "docs/check_t2"), d + "/docs/check_t2")
    shutil.copytree(HERE, d + "/harness/eval_t2", symlinks=True, ignore=shutil.ignore_patterns("golden", ".hol", "*Theory.*"))
    p = d + "/trusted_t2/%sScript.sml" % th; s = open(p).read()
    assert s.count(old) >= 1, (i, old)
    open(p, "w").write(s.replace(old, new, 1))
    env = dict(os.environ, PATH=os.environ["PATH"] + ":" + os.path.expanduser("~/clh-tools/HOL/bin") + ":" + os.path.expanduser("~/clh-tools/polyml/bin"))
    hm = subprocess.run(["Holmake"], cwd=d + "/trusted_t2", env=env, capture_output=True, text=True)
    if hm.returncode != 0: return [("BUILD-FAILED(trusted_t2 copy)", 0, 0)]
    hm = subprocess.run(["Holmake"], cwd=d + "/harness/eval_t2", env=env, capture_output=True, text=True)
    if hm.returncode != 0: return [("BUILD-FAILED(eval_t2 copy)", 0, 0)]
    env.update(GOLDEN=os.path.join(HERE, "golden"), OUT=d + "/out.txt", ONLY=fns)
    r = subprocess.run("hol < eval.sml", shell=True, cwd=d + "/harness/eval_t2", env=env, capture_output=True, text=True)
    rows = [l.split("\t") for l in r.stdout.splitlines() if l.startswith("ROW")]
    if not rows:
        open("/tmp/mutT2_fail_%d.log" % i, "w").write(r.stdout[-3000:] + r.stderr[-1000:])
        return [("HARNESS-FAILED(no rows)", 0, 0)]
    shutil.rmtree(d, ignore_errors=True)
    return [(x[1], int(x[3]), int(x[2])) for x in rows]
if __name__ == "__main__":
    which = [int(a) for a in sys.argv[1:]] or range(len(M))
    for i in which:
        b = run(i)
        det = [x for x in b if x[1] > 0 or x[0].startswith(("BUILD", "HARNESS"))]
        print("MUTATION %d (%s: %s -> %s): %s" % (i, M[i][0], M[i][1][:55].replace("\n", " "), M[i][2][:55].replace("\n", " "),
              ("DETECTED by " + ", ".join("%s %d/%d" % x for x in det)) if det else "NOT DETECTED (%s)" % ", ".join("%s 0/%d" % (x[0], x[2]) for x in b)), flush=True)
