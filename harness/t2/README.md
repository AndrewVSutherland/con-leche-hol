# harness/t2 — how `trusted_t2/` is generated from Lean (rules-tier soundness, real checker)

`sh harness/regen_check.sh <con-leche checkout>` reruns all of this on a copy and compares the output with `trusted_t2/`.

| file | purpose |
|---|---|
| `decls.txt` | the 506 trusted Lean declarations (+2 compiler-generated companions), in dependency order |
| `Export.lean` | Lean metaprogram: elaborated type, unfolding equation, constructor types, structure fields, matcher patterns of every declaration → `export.jsonl`; also proves `LawfulBEq` for every `BEq` instance met |
| `export.jsonl` | its output (committed; `regen_check.sh` checks that Lean reproduces it) |
| `gen.py` | `export.jsonl` → `trusted_t2/CLT_*Script.sml`, `TOP_STATEMENTS.txt`, `docs/check_t2/{pairing.tsv,explicit_terms.txt,theories.txt,varnames.txt,LAWFUL_BEQ.txt}` |
| `coremap.py` | the table Lean-core constant → HOL term (probed against Lean by `harness/eval_t2/Probes.lean`) |
| `manual.py` | the hand-written inputs: termination arguments, the lemma they need, names that must be annotated, reserved variable names |
