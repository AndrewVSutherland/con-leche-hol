# harness/eval_t2 — Lean-vs-HOL4 evaluation of the computable trusted T2 definitions (report: `docs/EVAL_REPORT_T2.md`)

| file | role |
|---|---|
| `run.sh`, `runbatch.sh` | HOL4 side against `golden/`: 16 batches (4 HOL processes at a time, each < 8 GB); exit 0 iff every case equal; per-function table; `ONLY=f1,f2`, `MAXCASES=n`, `BATCHES`, `JOBS` |
| `regen.sh` | `LEAN=<con-leche checkout> sh regen.sh`: regenerate `golden/` + `provenance.tsv` from Lean (parses `tests/e2e/*.ndjson` with the checker's own parser; ~1.5 min) |
| `Head.lean` | S-expression printers (inputs and results share one grammar), case builders `L0..L7` |
| `Fixtures.lean` | the Expr pool (real e2e declarations / subterms / random / hand-made) and the 16 environments (the checker's `declStep` fold) |
| `Cases.lean`, `Cases2.lean`, `Cases0.lean` (arity-0 constants, generated), `CasesProp.lean` (Decidable instances of 4 Prop defs) | one registration per trusted definition (inputs and `Lean f args` as the oracle) |
| `Probes.lean` | probes of Lean-core -> HOL entries of `harness/t2/coremap.py` (lists, Nat, words, hash map, `ZIP`) |
| `eval.sml` | HOL4 driver: decode the call type-directed, `EVAL`, print the normal form in the same grammar, compare strings. Contains the (untrusted) test-side machinery: model of Lean's 3 opaque hash functions, memoised/let-shared `CL_Expr_data` |
| `RESULT.txt`, `last_rows.tsv` | output of the last full run (per function) |
| `coverage.py`, `notevaluable.py`, `report_table.py` | coremap coverage table; list of the not evaluable definitions with reasons |
| `mutate.py` | sensitivity check on a COPY of `trusted_t2` |
| `golden/` | `<fn>.tsv` = `HOL const TAB args TAB Lean's result`; `pool.tsv` = shared Exprs (`@E`) and environments (`@V`) |
| `provenance.tsv` | where every pooled Expr/Env comes from |
