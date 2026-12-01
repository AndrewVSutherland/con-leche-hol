# harness/t3 — how `trusted_t3/` is generated from Lean (`ConLeche.model_exists`, the real checker)

`sh harness/regen_check.sh <con-leche checkout>` reruns all of this on a copy and compares the output with `trusted_t3/` (and, with
the roots of `harness/t4/roots.txt`, with `trusted_t4/`). Encoding decisions: `STATEMENT_MAP_T3.md`.

| file | purpose |
|---|---|
| `roots.txt` | the root of the closure: `ConLeche.model_exists` |
| `Export.lean` | closure walk from `roots.txt` over Lean's elaborated terms; proves and exports the 21 `eq_erased` equations → `export.jsonl` |
| `export.jsonl` | its output (committed; `regen_check.sh` checks that Lean reproduces it) |
| `Erasure.lean` | the 21 Lean theorems standalone (prints `docs/check_t3/ERASED_EQUATIONS.txt`) |
| `gen3.py` | extends `harness/t2/gen.py`: monads, arrays, hash containers, strings, the stratified definition of the mutual block with its derived equations and the uniqueness statement → `trusted_t3/CLT3_*`, `TOP_STATEMENTS.txt`, `docs/check_t3/*` |
| `coremap3.py`, `manual3.py`, `annotate.txt` | Lean-core constants added by T3 (probed against Lean by `harness/eval_coremap3`); termination arguments and entry points of the block; constants that carry their Lean type |
| `check_baseheap.py`, `baseheap/Holmakefile` | the HOL heap with the trusted theories and `rules/` from which `checker/` is built (`verify.sh` validates the Holmakefile against a fixed template) |
