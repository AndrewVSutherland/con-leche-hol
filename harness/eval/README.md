# harness/eval — Lean-vs-HOL4 evaluation of the trusted definitions (report: `docs/EVAL_REPORT.md`)

| file | role |
|---|---|
| `run.sh` | HOL4 side against `golden/` (exit 0 iff all cases equal; prints `function #inputs #mismatches`) |
| `regen.sh [--fixtures]` | `LEAN=<con-leche checkout> sh regen.sh`: regenerate `golden/` from Lean (`--fixtures`: also re-translate `tests/e2e` with `ndjson2fx.py`) |
| `Head.lean`, `Fixtures.lean`, `Main.lean` | Lean side (printers, fixtures translated from `tests/e2e`, hand-made/random inputs, one `cN "Fn" f args` per case); concatenated by `regen.sh` |
| `ndjson2fx.py`, `Fixtures.why` | tests/e2e kernel declarations -> Fragment `Decl` values; `.why` = why each fixture was picked |
| `eval.sml` | HOL4 driver: parse call, `EVAL`, print the normal form as S-expression, compare |
| `golden/` | `<fn>.tsv` = `HOL call<TAB>Lean's S-expression`; `pool.tsv` = shared inputs referenced as `@name@` |
| `mutate.py` | sensitivity check: mutate a COPY of `trusted/`, rerun, report how many cases notice |
