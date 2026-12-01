# harness

## Used by `verify.sh` (the part of the harness that decides PASS; see `docs/TRUST_MODEL.md`)

| file | purpose |
|---|---|
| `treecheck.py` | the tree that is built: only expected files, one theory per script and named like it, theory names unique, no Holmake hook or `hol` configuration file anywhere |
| `cheatscan.py` | forbidden-construct scan of every script: raw deny words (no lexing), deny rules on the lexed SML code, a closed allow-list for structure access |
| `verify_top.sml`, `hlib.sml` | the top theorems against the frozen statements (grammar of the trusted theories only, origin of every constant, tags, axioms, tag sweep over the whole ancestry) |
| `expect/T1.sml`, `expect/T3.sml`, `expect/T4.sml` | the main statements built constant by constant with explicit defining theories (no parser) |
| `trusted_dump.sml` | raw dump of every axiom, definition and theorem of the trusted theories (the session that checks the top theorems vs a fresh rebuild) |
| `t3/check_baseheap.py`, `mem_gib.sh` | the template of the base-heap Holmakefile; usable memory (4 GiB per parallel HOL job) |
| `eval/`, `eval_t2/`, `eval_t3/` | evaluation of the trusted definitions against Lean, one directory per tier (`docs/EVAL_REPORT*.md`) |

## Optional checks (each runs from a clean clone; outputs of the runs for this release: `docs/verify/`)

| command | what it checks |
|---|---|
| `bash harness/selftest/run.sh` | `verify.sh` itself, on 27 small planted trees: each forgery must fail at the expected check, the honest control must pass (30 s) |
| `sh harness/regen_check.sh <con-leche checkout>` | the trusted theories of T2, T3, T4 are the generators' output on Lean's elaborated terms: reruns the Lean exporters (`t2/`, `t3/`, `t4/`) and the generators on a copy and compares byte for byte; also reruns `t3/Erasure.lean` (12 s on a built checkout) |
| `sh harness/eval_prelude/run.sh` | the 41 hand-written definitions of `trusted_t3/CLT3_PreludeScript.sml` against the Lean core functions they transcribe (80 s) |
| `sh harness/eval_coremap3/run.sh` | the generator's Lean-core translation table for T3 (`t3/coremap3.py`) against Lean, on edge cases (60 s); `sanity.sh` checks that wrong translations are noticed |
| `python3 harness/check_rules.py <con-leche checkout>/whitepaper/Fragment/Rules.lean trusted/FragT_RulesScript.sml` | T1: the 43 typing rules of the HOL inductive definition against the Lean constructors, argument by argument (output: `docs/check/RULES_CHECK.txt`) |

`<con-leche checkout>`: github.com/leanprover/con-leche at commit `4d3983423b57b7aa127118e1677517e5b40b959e`, built with `lake build`
(Lean 4.36.0, installed by `elan` from its `lean-toolchain`). The evaluation directories also have a `regen.sh` that recomputes Lean's
side of their test files from such a checkout (`LEAN=<checkout> sh regen.sh`) and a `mutate.py` that checks that one-line mutations of
a copy of the trusted theories are noticed.

## Generators (`t2/`, `t3/`, `t4/`, `holname.py`, `Ranges.lean.in`)

How the trusted theories of T2, T3 and T4 are produced from Lean; see the README of each directory. `t4/t4_from_gen.py` extracts
`trusted_t4/` from the T3 generator's output on the extended roots; `t4/composed_statements.txt` holds the two T4 statements that are
written by hand.
