# harness/eval_t3 — Lean-vs-HOL4 evaluation of the trusted T3 definitions (report: `docs/EVAL_REPORT_T3.md`)

Reuses `harness/eval_t2` (Head.lean printers, Fixtures.lean real e2e pool, Cases.lean helpers) and its HOL driver.

| file | role |
|---|---|
| `run.sh`, `runbatch.sh` | HOL4 side against `golden/` (28 files and the 16 streams; 4 HOL processes, each < 8 GB, ~7 min); exit 0 iff every case equal; `ONLY=f1,f2`, `MAXCASES=n`, `TIMEOUT=s`, `TRACE=1 TRACEOUT=f` (member coverage) |
| `regen.sh` | `LEAN=<con-leche checkout> sh regen.sh`: regenerate `golden/` and `golden_e2e_small/` from Lean (`STEP=1` also `golden_step/`, not used by `run.sh`) |
| `eval.sml` | HOL4 driver (decoder / printer / compare as T2) + the T3 test-side EVAL machinery: model of the 3 opaque hashes, memoised `Expr.data`, `idx = FEMPTY` rules, numeral-vs-`SUC` conversions, `fupd`-chain rules, wrappers `CL_EvalWrap_*`, optional tracing |
| `Erased.lean` + `Main3.lean` | the 21 erased-walk functions: ORIGINAL Lean functions (memo machinery) as oracle, on the T2 fixtures (real e2e declarations) |
| `EntryPts.lean` | the six entry points of the 69-function block (`whnfI whnfCoreI inferI ensureSortI defeqI defeqEI`) on small hand-made terms and environments, fuel 2^62 and 0 to 5, eager both ways |
| `E2E.lean` | per-declaration `declStep` resumed from the environment before each record (`mkFEnv env`) of the e2e files < 12 KB (Lean's results, exact errors + resulting Env); too slow for EVAL, see report |
| `E2ESmall.lean`, `e2e.sml`, `golden_e2e_small/` | 16 whole declaration streams through `checkDecls` (Lean) and `CL_Cached_checkDecls` (HOL) |
| `mutate.py` | sensitivity check on copies of trusted_t2/trusted_t3 |
| `golden/` | `<hol const>.tsv` = `const TAB args TAB Lean's result` |
| `RESULT.txt`, `last_rows.tsv` | output of the last full run (per function) |
| `provenance.tsv` | origin of every pooled Expr/Env of `golden/pool.tsv` |
| `CL_EvalLemmasScript.sml`, `Holmakefile` | `Holmake` here builds the Char lemmas against trusted_t2+t3 |

