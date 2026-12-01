#!/usr/bin/env python3
"""Sensitivity check of the evaluation harness: apply ONE small semantic mutation to a COPY of trusted/ (never to trusted/ itself),
rebuild the copy, run the HOL side on the golden data and report how many cases catch it.   usage: mutate.py [N ...]  (mutation numbers; default all)"""
import subprocess, shutil, os, sys, re
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, "../.."))
M = [  # (file, old, new, functions expected to notice)
 ("FragT_Syntax", "Expr_liftN n (Expr_pi A B) k = Expr_pi (Expr_liftN n A k) (Expr_liftN n B (k + 1))", "Expr_liftN n (Expr_pi A B) k = Expr_pi (Expr_liftN n A k) (Expr_liftN n B k)", "Expr_liftN"),
 ("FragT_Syntax", "Expr_bvar (if i < k then i else i + n)", "Expr_bvar (if i <= k then i else i + n)", "Expr_liftN"),
 ("FragT_Syntax", "Expr_instChainAt (Expr_inst e a (d + LENGTH as)) as d", "Expr_instChainAt (Expr_inst e a (d + LENGTH as + 1)) as d", "Expr_instChainAt"),
 ("FragT_Level", "Level_subst ps ls (Level_imax a b) = Level_imax", "Level_subst ps ls (Level_imax a b) = Level_max", "Level_subst"),
 ("FragT_Level", "if b = 0 then 0 else MAX a b", "if a = 0 then 0 else MAX a b", "Level_imaxNat"),
 ("FragT_Scope", "Expr_closedAt k (Expr_pi A B) = (Expr_closedAt k A /\\ Expr_closedAt (k + 1) B)", "Expr_closedAt k (Expr_pi A B) = (Expr_closedAt k A /\\ Expr_closedAt k B)", "Expr_closedAt"),
 ("FragT_Env", "(n, ci) :: env.consts", "env.consts ++ [(n, ci)]", "Env_add"),
 ("FragT_Spec", "d + NestInfo_nPK N - 1 - N.p", "d + NestInfo_nPK N - N.p", "NestInfo_memberVar"),
 ("FragT_IsModel", "mot < q /\\", "mot <= q /\\", "minorsOf"),
 ("FragT_Decl", "Field_reflexive [] (MAP (\\x. Expr_liftN k x 0) N.idx)", "Field_reflexive [] (MAP (\\x. Expr_liftN k x 1) N.idx)", "IndSpec_classField"),
 ("FragT_Decl", "~ Expr_usesVar (LENGTH tele - 1 - t + i) TT", "~ Expr_usesVar (LENGTH tele - t + i) TT", "IndSpec_fieldNoRecDep"),
 ("FragT_Decl", "Expr_atCtx nF k 0 (IndSpec_n SS + 1) t TT", "Expr_atCtx nF k 0 (IndSpec_n SS) t TT", "IndSpec_ihVal"),
 ("FragT_Decl", "SOME N => IndSpec_classTy SS N k\n     | NONE => Expr_sort Level_zero)", "SOME N => IndSpec_classTy SS N k\n     | NONE => Expr_sort (Level_succ Level_zero))", "IndSpec_fieldDom"),
 ("FragT_Decl", "(Field_ordinary _) = Expr_sort Level_zero /\\\n  IndSpec_ihTy nF k l oo (Field_reflexive", "(Field_ordinary _) = Expr_sort (Level_succ Level_zero) /\\\n  IndSpec_ihTy nF k l oo (Field_reflexive", "IndSpec_ihTy"),
 ("FragT_Decl", "(IndSpec_classArgs SS N 0) k)) /\\", "(IndSpec_classArgs SS N 1) k)) /\\", "IndSpec_classField"),
 ("FragT_Level", "    | NONE => Level_param n\nEnd", "    | NONE => Level_zero\nEnd", "Level_lookupLevel"),
 ("FragT_Level", "Level_eval phi l + 1", "Level_eval phi l + 2", "Level_eval"),
 ("FragT_Decl", "LENGTH N.args + 1 = NestInfo_nPK N", "LENGTH N.args = NestInfo_nPK N", "IndSpec_NestScoped"),
 ("Frag_Prelude", "SOME b => b :: List_filterMap f as", "SOME b => List_filterMap f as", "List_filterMap"),
]
def run(i):
    f, old, new, fns = M[i]
    if new is None: return None
    d = "/tmp/mut%d" % i
    shutil.rmtree(d, ignore_errors=True); shutil.copytree(os.path.join(ROOT, "trusted"), d + "/trusted", symlinks=True)
    p = d + "/trusted/%sScript.sml" % f; s = open(p).read()
    assert s.count(old) >= 1, (i, old)
    open(p, "w").write(s.replace(old, new, 1))
    env = dict(os.environ, PATH=os.environ["PATH"] + ":" + os.path.expanduser("~/clh-tools/HOL/bin") + ":" + os.path.expanduser("~/clh-tools/polyml/bin"))
    hm = subprocess.run(["Holmake"], cwd=d + "/trusted", env=env, capture_output=True, text=True)
    if hm.returncode != 0: return [("BUILD-FAILED", 0, 0)]
    env.update(GOLDEN=os.path.join(HERE, "golden"), OUT=d + "/out.txt", ONLY=",".join([fns, "Decl_apply(fold)", "IndSpec_recType", "IndSpec_rules", "IndSpec_rulesN", "IndSpec_recTypeN"]))
    r = subprocess.run("hol < %s/eval.sml" % HERE, shell=True, cwd=d + "/trusted", env=env, capture_output=True, text=True)
    if "ROW" not in r.stdout: return [("HARNESS-FAILED(no rows)", 0, 0)]
    rows = [l.split("\t") for l in r.stdout.splitlines() if l.startswith("ROW")]
    bad = [(x[1], int(x[3]), int(x[2])) for x in rows if int(x[3]) > 0]
    return bad
if __name__ == "__main__":
    which = [int(a) for a in sys.argv[1:]] or range(len(M))
    for i in which:
        b = run(i)
        if b is None: continue
        print("MUTATION %d (%s: %s -> %s): detected by %s" % (i, M[i][0], M[i][1][:50].replace("\n"," "), M[i][2][:50].replace("\n"," "), ", ".join("%s %d/%d" % x for x in b) or "NOTHING (not detected)"), flush=True)
