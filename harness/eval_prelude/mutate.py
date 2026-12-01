#!/usr/bin/env python3
"""Sensitivity check of harness/eval_prelude: ONE one-line semantic mutation of a COPY of trusted_t3/CLT3_PreludeScript.sml per run (never the original),
in scratch/m<N>/ with its own Holmakefile (INCLUDES = trusted_t2 only), rebuilt there with Holmake, then the whole golden/ is evaluated against the
mutated theory (run.sh with RUNDIR=scratch/m<N>).  Reports, per mutation, the golden files that notice it (cases noticing / cases).
usage: python3 mutate.py [N ...]      (mutation numbers; default all; at most 2 HOL processes at a time; ~2 min per mutation; KEEP=1 keeps scratch/m<N>)
A mutation counts as DETECTED when run.sh exits 1 (some golden case differs); the line "loaded by HOL" shows the definition the run really evaluated."""
import subprocess, shutil, os, sys, re
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.abspath(os.path.join(HERE, "../.."))
M = [  # (kind, definition, old text (must occur exactly once), new text, golden file of the mutated function)
 ("range bound off by one (omega U+03C9 excluded)", "CL_Lean_isLetterLike_def",
  "(0x3b1 <= v /\\ v <= 0x3c9 /\\ v <> 0x3bb)", "(0x3b1 <= v /\\ v <= 0x3c8 /\\ v <> 0x3bb)", "CL_Lean_isLetterLike"),
 ("range bound off by one (U+209D included)", "CL_Lean_isSubScriptAlnum_def",
  "(0x2090 <= v /\\ v <= 0x209c)", "(0x2090 <= v /\\ v <= 0x209d)", "CL_Lean_isSubScriptAlnum"),
 ("wrong base (10 -> 16)", "CL_Nat_repr_def",
  "CL_Nat_repr n = CL_Nat_toDigits 10 n", "CL_Nat_repr n = CL_Nat_toDigits 16 n", "CL_Nat_repr"),
 ("swapped operands (separator after the element)", "CL_String_intercalate_go_def",
  "CL_String_intercalate_go (acc ++ s ++ a) s as", "CL_String_intercalate_go (acc ++ a ++ s) s as", "CL_String_intercalate_go"),
 ("state not threaded (continuation gets the old state)", "CL_StateT_bind_def",
  "(\\(a, s'). f a s')", "(\\(a, s'). f a s)", "CL_StateT_bind"),
 ("off by one (digit 15 is no longer 'f')", "CL_Nat_digitChar_def",
  "else if n < 16 then CL_Char_ofNat (87 + n)", "else if n < 15 then CL_Char_ofNat (87 + n)", "CL_Nat_digitChar"),
 ("dropped element (kept results are not consed)", "CL_List_filterMapM_opt_def",
  "| SOME bs => SOME (case ob of NONE => bs | SOME b => b :: bs)))", "| SOME bs => SOME (case ob of NONE => bs | SOME b => bs)))", "CL_List_filterMapM_opt"),
 ("order of effects reversed (the LAST failing element's error)", "CL_List_forM_exc_def",
  "CL_List_forM_exc (a :: as) f = CL_Except_bind (f a) (\\u. CL_List_forM_exc as f)",
  "CL_List_forM_exc (a :: as) f = CL_Except_bind (CL_List_forM_exc as f) (\\u. f a)", "CL_List_forM_exc"),
 ("fuel off by one (n + 1 -> n)", "CL_Nat_toDigits_def",
  "CL_Nat_toDigits base n = CL_Nat_toDigitsCore base (n + 1) n []", "CL_Nat_toDigits base n = CL_Nat_toDigitsCore base n n []", "CL_Nat_toDigits"),
 ("swapped arguments (f a init)", "CL_List_foldlM_exc_def",
  "CL_Except_bind (f init a) (\\b. CL_List_foldlM_exc f b as)", "CL_Except_bind (f a init) (\\b. CL_List_foldlM_exc f b as)", "CL_List_foldlM_exc"),
 ("range bound off by one ('z' not upper-cased)", "CL_Char_toUpper_def",
  "CL_Char_toNat c <= 122 then CL_Char_ofNat (CL_Char_toNat c - 32)", "CL_Char_toNat c < 122 then CL_Char_ofNat (CL_Char_toNat c - 32)", "CL_Char_toUpper"),
 ("index step off by one (i + 1 -> i + 2)", "CL_List_findIdxQ_go_def",
  "if p a then SOME i else CL_List_findIdxQ_go p as (i + 1)", "if p a then SOME i else CL_List_findIdxQ_go p as (i + 2)", "CL_List_findIdxQ_go"),
 ("comparison off by one (n >= 2 -> n > 2)", "CL_Nat_log2_def",
  "if n >= 2 then CL_Nat_log2 (n DIV 2) + 1 else 0", "if n > 2 then CL_Nat_log2 (n DIV 2) + 1 else 0", "CL_Nat_log2"),
 ("wrong constant ('!' = 33 -> 34)", "CL_Lean_isIdRest_def",
  "CL_Char_toNat c = 39 \\/ CL_Char_toNat c = 33 \\/", "CL_Char_toNat c = 39 \\/ CL_Char_toNat c = 34 \\/", "CL_Lean_isIdRest"),
 ("result not reversed (last occurrence order)", "CL_List_eraseDups_loop_def",
  "CL_List_eraseDups_loop [] bs = REVERSE bs", "CL_List_eraseDups_loop [] bs = bs", "CL_List_eraseDups_loop"),
 ("wrong branch (the fallback is returned for a non-empty list)", "CL_List_headD_def",
  "CL_List_headD (a :: as) d = a", "CL_List_headD (a :: as) d = d", "CL_List_headD"),
 ("order of effects reversed (tail before head: state threading and first error)", "CL_List_mapM_st_def",
  "CL_StateT_bind (f a) (\\b. CL_StateT_bind (CL_List_mapM_st f as) (\\bs. CL_StateT_pure (b :: bs)))",
  "CL_StateT_bind (CL_List_mapM_st f as) (\\bs. CL_StateT_bind (f a) (\\b. CL_StateT_pure (b :: bs)))", "CL_List_mapM_st"),
]
ENV = dict(os.environ, PATH=os.environ["PATH"] + ":" + os.path.expanduser("~/clh-tools/polyml/bin") + ":" + os.path.expanduser("~/clh-tools/HOL/bin"), HOL_NOCONFIG="1")
def run(i):
    kind, dname, old, new, target = M[i]
    d = os.path.join(HERE, "scratch", "m%d" % i)
    shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
    open(os.path.join(d, "Holmakefile"), "w").write("INCLUDES = ../../../../trusted_t2\n")
    s = open(os.path.join(ROOT, "trusted_t3", "CLT3_PreludeScript.sml")).read()
    assert s.count(old) == 1, (i, old, s.count(old))
    open(os.path.join(d, "CLT3_PreludeScript.sml"), "w").write(s.replace(old, new))
    hm = subprocess.run(["Holmake", "--no_preexecs", "--no_prereqs"], cwd=d, env=ENV, capture_output=True, text=True)
    open(os.path.join(d, "holmake.log"), "w").write(hm.stdout + hm.stderr)
    if hm.returncode != 0:
        return (i, "BUILD-FAILED", [], "")
    env = dict(ENV, RUNDIR=d, OUTDIR=os.path.join(d, "out"), GOLDEN=os.path.join(HERE, "golden"), SHOWDEF=dname)
    env.pop("ONLY", None)
    r = subprocess.run(["sh", os.path.join(HERE, "run.sh")], env=env, capture_output=True, text=True)
    log = open(os.path.join(d, "out", "hol.log"), errors="replace").read()
    shown = re.search(r"SHOWDEF [^\n]*(?:\n(?!ROW|> |\n)[^\n]*)*", log)      # the definition HOL loaded: must be the mutated one
    rows = [l.split("\t") for l in log.splitlines() if l.startswith("ROW")]
    status = {0: "NOT-DETECTED", 1: "DETECTED"}.get(r.returncode, "HARNESS-FAILED(exit %d)" % r.returncode)
    if r.returncode in (0, 1) and not os.environ.get("KEEP"):
        shutil.rmtree(d, ignore_errors=True)                                  # no mutated copy of a trusted file is left behind
    return (i, status, [(x[1], int(x[3]), int(x[2])) for x in rows], " ".join(shown.group(0).split()) if shown else "")
if __name__ == "__main__":
    which = [int(a) for a in sys.argv[1:]] or list(range(len(M)))
    out = open(os.path.join(HERE, "MUTATION_RESULT.txt"), "a" if sys.argv[1:] else "w")
    with ThreadPoolExecutor(max_workers=2) as ex:
        for (i, status, rows, shown) in ex.map(run, which):
            kind, dname, old, new, target = M[i]
            det = [x for x in rows if x[1] > 0]
            tgt = [x for x in rows if x[0] == target]
            line = "MUTATION %d  %s  [%s]\n    %s   ->   %s\n    %s; target file %s: %s; noticed by: %s\n    loaded by HOL: %s\n" % (
                i, dname.replace("_def", ""), kind, old, new, status, target,
                ("%d/%d" % (tgt[0][1], tgt[0][2])) if tgt else "-", ", ".join("%s %d/%d" % x for x in det) or "none", shown[:400])
            print(line, flush=True); out.write(line); out.flush()
