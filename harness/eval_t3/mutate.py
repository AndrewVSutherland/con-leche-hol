#!/usr/bin/env python3
"""Sensitivity check of the T3 evaluation harness: apply ONE small semantic mutation to a COPY of trusted_t2 + trusted_t3 (never to the originals), rebuild only the
mutated theory in the copy, run the HOL side on the committed golden data of the functions that should notice, and report how many cases do.
Only the theories up to the mutated one are loaded in the copy (docs/check_t3/theories.txt is truncated there; later theories are not rebuilt).
usage: mutate.py [N ...]   (mutation numbers; default all)"""
import subprocess, shutil, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, "../.."))
E = "CLT3_Cached_ExprOpsC"; C = "CLT3_Cached_CoreC"
EP = "CL_EvalWrap_defeqI,CL_EvalWrap_defeqEI,CL_EvalWrap_whnfI,CL_EvalWrap_whnfCoreI,CL_EvalWrap_inferI,CL_EvalWrap_ensureSortI"
M = [  # (theory, old, new, golden files that should notice)
 (E, "CL_Expr_bvar i => (if i >= c then CL_Expr_mkBvar (i + amount) else e)", "CL_Expr_bvar i => (if i > c then CL_Expr_mkBvar (i + amount) else e)", "CL_Expr_liftLooseBVarsC"),
 (E, "(if i = d then v else if i > d then CL_Expr_mkBvar (i - 1) else e)", "(if i = d then v else if i > d then CL_Expr_mkBvar i else e)", "CL_Expr_instantiate1C"),
 (E, "CL_Expr_depthP (CL_Expr_proj _ _ sub) = CL_Expr_depthP sub + 1", "CL_Expr_depthP (CL_Expr_proj _ _ sub) = CL_Expr_depthP sub + 2", "CL_Expr_depthC"),
 (E, "<=> lo <= i /\\ i < hi)", "<=> lo <= i /\\ i <= hi)", "CL_Expr_nestOccC"),
 (E, "(if idx = d then CL_Expr_mkBvar k else e)", "(if idx = d then CL_Expr_mkBvar (k + 1) else e)", "CL_Expr_abstract1C"),
 (E, "CL_Option_getD (f i) (CL_Expr_fvar i ty)", "CL_Expr_fvar i ty", "CL_Expr_replaceFVarsC"),
 (E, "CL_Expr_hasLooseBVarBC i e <=> if CL_Expr_bvarB e <= i then F", "CL_Expr_hasLooseBVarBC i e <=> if CL_Expr_bvarB e <= i + 1 then F", "CL_Expr_hasLooseBVarBC"),
 (E, "case CL_Expr_fvarB e = 0 of T => T | F => CL_Expr_wscopedBP e d", "case CL_Expr_fvarB e = 0 of T => F | F => CL_Expr_wscopedBP e d", "CL_Expr_wscopedBC"),
 (C, "(if LENGTH us = LENGTH cv.levelParams then", "(if ~(LENGTH us = LENGTH cv.levelParams) then", EP),
 (C, "CL_Cached_betaPeelI mode fe eager lv depth body s args (i + 1)", "CL_Cached_betaPeelI mode fe eager lv depth body s args (i + 2)", EP),
 (C, "CL_StateT_pure (CL_WhnfStep_cont (CL_Cached_mkAppRange e' args i (LENGTH args))))", "CL_StateT_pure (CL_WhnfStep_cont (CL_Cached_mkAppRange e' args i (LENGTH args - 1))))", EP),
 ("CLT3_Cached_StateC", "if l = r then\n      CL_StateT_pure (SOME T)", "if l = r then\n      CL_StateT_pure (SOME F)", EP, C),
]
def run(i):
    th, old, new, fns = M[i][:4]; build = M[i][4] if len(M[i]) > 4 else th
    d = "/tmp/mutT3_%d" % i
    shutil.rmtree(d, ignore_errors=True); os.makedirs(d + "/harness"); os.makedirs(d + "/docs")
    for t in ("trusted_t2", "trusted_t3"):
        subprocess.run(["cp", "-a", os.path.join(ROOT, t), d + "/" + t], check=True)
    shutil.copytree(os.path.join(ROOT, "docs/check_t2"), d + "/docs/check_t2")
    shutil.copytree(os.path.join(ROOT, "docs/check_t3"), d + "/docs/check_t3")
    shutil.copytree(HERE, d + "/harness/eval_t3", symlinks=True, ignore=shutil.ignore_patterns("golden*", "*Theory.*", "dev*"))
    ths = [l.strip() for l in open(d + "/docs/check_t3/theories.txt") if l.strip()]
    open(d + "/docs/check_t3/theories.txt", "w").write("\n".join(ths[:ths.index(build) + 1]) + "\n")
    p = d + "/trusted_t3/%sScript.sml" % th; s = open(p).read()
    assert s.count(old) >= 1, (i, old)
    open(p, "w").write(s.replace(old, new, 1))
    env = dict(os.environ, PATH=os.environ["PATH"] + ":" + os.path.expanduser("~/clh-tools/HOL/bin") + ":" + os.path.expanduser("~/clh-tools/polyml/bin"))
    hm = subprocess.run(["Holmake", "%sTheory.uo" % build], cwd=d + "/trusted_t3", env=env, capture_output=True, text=True)
    if hm.returncode != 0:
        open("/tmp/mutT3_fail_%d.log" % i, "w").write(hm.stdout[-3000:] + hm.stderr[-1000:]); return [("BUILD-FAILED(trusted_t3 copy)", 0, 0)]
    hm = subprocess.run(["Holmake"], cwd=d + "/harness/eval_t3", env=env, capture_output=True, text=True)
    if hm.returncode != 0: return [("BUILD-FAILED(eval_t3 copy)", 0, 0)]
    snap = d + "/eval_snapshot.sml"; shutil.copy(d + "/harness/eval_t3/eval.sml", snap)
    env.update(GOLDEN=os.path.join(HERE, "golden"), OUT=d + "/out.txt", ONLY=fns, MAXCASES=os.environ.get("MAXCASES", "1000000"), TIMEOUT="60")
    r = subprocess.run("hol --maxheap 7000 < %s" % snap, shell=True, cwd=d + "/harness/eval_t3", env=env, capture_output=True, text=True)
    rows = [l.split("\t") for l in r.stdout.splitlines() if l.startswith("ROW")]
    if not rows:
        open("/tmp/mutT3_fail_%d.log" % i, "w").write(r.stdout[-3000:] + r.stderr[-1000:])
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
