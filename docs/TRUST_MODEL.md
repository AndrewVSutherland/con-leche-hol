# What `./verify.sh` establishes, and what it rests on

This file is for a reader who wants to know how much to believe a `VERIFY <tier>: PASS`. It lists what is trusted, the attacks
the checks were tested against, and what remains outside any check. The proof scripts are treated as **untrusted programs**:
nothing about them is assumed beyond what the HOL4 kernel and the small harness listed in section 2 check, as if they had been
written to pass the checks rather than to be proofs.

## 1. The claim

For each tier, `PASS` means: the theorems named in the tier table of `verify.sh` are theorems of HOL4 (pinned release, standard
kernel), with no hypotheses, with exactly the statements of the tier's frozen `TOP_STATEMENTS.txt` read over the tier's frozen
definitions, derived without oracles and from HOL4's four standard axioms only.

It does **not** by itself mean that these statements say about Lean's checker what the Lean theorems say. That is the fidelity of
the frozen definitions (section 5).

## 2. Trusted base

| what | why it is trusted | how it can be re-checked |
|---|---|---|
| HOL4 `trindemossen-2` (commit `bdc6917`), Poly/ML 5.9.2 (commit `4557554`) | the logic and its implementation | `verify.sh` builds both from the upstream repositories at the pinned commits, which are the upstream release tags |
| the frozen directories `trusted/`, `trusted_t2/`, `trusted_t3/`, `trusted_t4/` (definitions and statements) | they say what is proved | `FROZEN.sha256`; `STATEMENT_MAP*.md`; `harness/regen_check.sh` (section 5) |
| `verify.sh`, `harness/cheatscan.py`, `harness/treecheck.py`, `harness/verify_top.sml`, `harness/hlib.sml`, `harness/trusted_dump.sml`, `harness/expect/*.sml`, `harness/t3/check_baseheap.py`, `harness/mem_gib.sh` | they decide PASS | read them (about 960 lines); `harness/selftest/run.sh` runs `verify.sh` on 27 planted trees (section 4) |
| the four uninterpreted constants (`CL_natBigHash`, `CL_mixHash`, `CL_String_hash`, `CL_Expr_hasStrLitGo`) | Lean `opaque`/`partial` functions; no axiom constrains them | allow-list in `verify.sh`, declared only in frozen files |

Everything in `fragment/`, `rules/`, `checker/`, `consistency/` (2,141 proof scripts, 346,000 lines) is **not** trusted.

## 3. Why a text scan is needed at all

HOL4 checks every inference in its kernel and records in a theorem's *tag* whether an oracle was used; `verify.sh` requires the
tag of each top theorem to be exactly `DISK_THM` (the mark of a theorem loaded from an ancestor theory's file). But a proof script
is an SML program with the whole system at hand, and some routes to a theorem leave **no trace in tags**. An audit of the kernel
signature of the pinned HOL4 (`src/prekernel/FinalThm-sig.sml`: the functions that return a `thm` without taking one are `ASSUME`,
`REFL`, `BETA_CONV`, `ALPHA`, `mk_thm`, `mk_oracle_thm`, `mk_axiom_thm`, `disk_thm`) and of everything a script can reach gives:

| route | trace | closed by |
|---|---|---|
| `mk_thm`, `mk_oracle_thm`, `cheat`, oracle libraries (SAT/SMT `*_ORACLE_*`), `Holmake --fast`, `set_prover` | oracle tag, kept on disk | tag check of the top theorems, tag sweep over every definition and theorem of the ancestry (about 21,800 in 2,142 theories for T3), `no-CHEATED`, scan |
| `new_axiom` | listed in the theory's axioms (the *tag* of a derived theorem loses it on disk) | axiom allow-list over the whole ancestry, scan |
| `Thm.mk_axiom_thm` called directly (in HOL4 only `Theory.new_axiom` calls it) | **none**: not registered in any theory | scan |
| `Thm.disk_thm`, and the theory-file readers built on it (`SharingTables`, `ThyDataSexp`, `TheoryReader`) | **none**: tag is exactly `DISK_THM` | scan |
| writing files or running commands from a script (replace a built `*Theory.dat`, a source, an object) | **none** | scan; `sources-unchanged`; `trusted-objects` |
| compiling SML text at run time (`PolyML.*`, `use`, `QUse`, `Meta`, `smlExecute`), casts (`RunCall`, `Unsafe`, `ObjMagic`) | **none** | scan |
| `adjoin_to_theory` (SML code stored in a theory file: runs whenever the theory is loaded, also in the checking session), early `export_theory`, `delete_binding` | **none** | scan |
| a script with the name of a frozen trusted theory in a proof directory (it shadows the trusted one: same theory and constant names, other definitions) | **none** | `tree` (names unique), `trusted-objects` |
| a directory reached only through a Holmakefile `INCLUDES` (built and loaded, never scanned) | **none** | `INCLUDES` must be scanned dirs of the tier |
| `.hol_preexec` (Holmake **executes** its text before building; it also looks in parent directories), `.holpath` | **none** | `Holmake --no_preexecs`; `tree`; refusal if one exists above the scratch dir |
| a user's `hol-config` loaded by the interactive `hol` of the checking sessions | **none** | `HOL_NOCONFIG=1` |
| stray files in a built directory (extra `.sml`, heaps, objects), a non-empty scratch directory (old objects reused) | **none** | `tree` (file allow-list); refusal |
| a constant with a trusted constant's name defined in an untrusted theory; a statement with an unknown name (HOL parses it as a variable) | none | statement parsed with a grammar of the trusted theories only, must be closed; origin of every constant and type; parser-free statements |

The scan (`harness/cheatscan.py`) has three layers so that it does not depend on one lexer: (1) *raw*: 30 words (`disk_thm`,
`mk_thm`, `PolyML`, `openOut`, `cheat`, ...) may not occur anywhere in a scanned file, comments, strings and term text included;
(2) deny rules on the SML code, lexed in two ways whose findings are united; (3) a closed world for structure access in SML code:
every `Structure.member` and every `open` must be on an allow-list (the ML basis and HOL's syntax/tactic structures; `Theory`, `Tag`,
`Definition`, `OS`, ... are not on it; `Thm`, `TextIO`, `DB`, `Globals`, `Feedback`, `HolKernel`, `Portable`, `Time` only with the
few members the scripts use), and scripts may not declare structures. The allow-list is exactly what the 2,283 scripts of the repository use.

## 4. The checks, and the planted attacks they were tested against

`harness/selftest/run.sh` builds a toy repository per case (one frozen definition `tt_p n <=> n = n + 1`, the frozen FALSE statement
`?n. tt_p n`), plants one attack, runs the real `verify.sh` on it and compares verdict and failing check with the expectation.
27 of 27 behave as expected.

| check of `verify.sh` | what it requires | selftest cases |
|---|---|---|
| `tree` | only `*Script.sml`, `Holmakefile`, `FROZEN.sha256`, `TOP_STATEMENTS.txt`, `README.md`, `.gitignore` in a built dir; one theory per script, named like the file; theory names unique across the tier; no hook/config file in the tree | `shadow_theory`, `preexec_hook`, `preexec_root`, `stray_sml`, `header_mismatch` |
| `frozen:<dir>`, `statements-frozen` | `sha256sum -c FROZEN.sha256`; no unlisted script; the statements file is listed | `frozen_modified`, `frozen_unlisted` |
| `cheat-scan` | no forbidden construct (three layers, above); Holmakefile lines only `INCLUDES` (dirs of the tier); the `new_constant` list | `disk_thm`, `disk_thm_hidden`, `cheat`, `mk_thm`, `oracle`, `new_axiom`, `lexer_trick`, `compile_string`, `use_variable`, `struct_access`, `struct_alias`, `adjoin`, `file_write`, `holmake_fast` |
| `clean-build`, `no-CHEATED` | `Holmake --no_preexecs` builds every script in an empty scratch copy; no `CHEAT` in the output | `cheat`, `nonempty_scratch` |
| `top-theorems` | each top theorem: found, no hypotheses, conclusion alpha-equivalent to the frozen statement parsed with a trusted-only grammar and closed, every constant/type from a trusted or HOL library theory, tags exactly `DISK_THM`; where `harness/expect/<tier>.sml` exists, also alpha-equivalent to a term built constant by constant with explicit defining theories (no parser); no oracle or axiom tag on any definition or theorem of the whole ancestry | `wrong_statement`, `const_shadow`, `hypothesis`, `top_missing` |
| `axioms` | the axioms of all ancestor theories are HOL4's four | `new_axiom` |
| `trusted-objects` | every axiom, definition and theorem of the trusted theories, as the checking session loads them from the build, equals a fresh rebuild of the frozen sources (raw dump, sha256) | `shadow_theory`, `file_write` |
| `eval` | the tier's evaluation tests (HOL `EVAL` = Lean, on the committed inputs) | — |
| `sources-unchanged` | every source file of the scratch tree is byte-identical before the build and after the checks | `file_write` |

## 5. Fidelity of the frozen definitions (what is proved is about Lean's checker)

Not checked by `verify.sh`. Evidence, strongest first:

1. **Generated, reproducibly.** 125 of the 127 theories of `trusted_t2/`, `trusted_t3/`, `trusted_t4/` and the T2–T4 statements are the
   output of `harness/t2/gen.py` / `harness/t3/gen3.py` on Lean's *elaborated* declarations. `sh harness/regen_check.sh <Lean checkout>`
   reruns the Lean exporters and the generators and compares: byte-identical (Lean 4.36.0, con-leche `4d39834`).
   Hand-written: `CLT_Prelude`, `CLT3_Prelude` (Lean core functions), and all 15 theories of `trusted/` (T1).
2. **Evaluation against Lean** on committed inputs, 0 mismatches: 50,505 cases over 143 functions (T1), 43,247 over 286 (T2),
   12,161 over 27 (T3: the 21 erased walks and the six entry points of the checker's core) and 16 whole declaration streams
   through `checkDecls`, accepted and rejected (all part of `verify.sh`); and 107,943 cases over the 41 hand-written definitions
   of `CLT3_Prelude` (`harness/eval_prelude`), and 36,472 probes of the 74 Lean core constants that T3 adds to the generator's
   translation table (`harness/eval_coremap3`: the HOL term each entry produces against the Lean function). Planted one-line
   mutations of the definitions are detected (18 of 18 in T1, 28 of 28 in T2, 12 of 12 in T3, 17 of 17 in the prelude; 37 of 37
   deliberately wrong table entries). The gaps are listed in `docs/EVAL_REPORT_T3.md`: no inductive block and no stream with
   dependent records was evaluated end to end.
3. **Lean-side proofs**: the 21 `eq_erased` equations and the `eq_def` equations of the 69-function block are Lean theorems
   (`harness/t3/Erasure.lean`; axioms `propext`, `Classical.choice`, `Quot.sound`); `CL_Cached_block_unique` is proved in HOL.
4. **Reading**: `STATEMENT_MAP.md`, `STATEMENT_MAP_T2.md`, `STATEMENT_MAP_T3.md`, `STATEMENT_MAP_T4.md` pair every trusted HOL declaration
   with its Lean original and explain each encoding decision.

The generators' translation rules are the part a human reader still has to trust or read; the two hand-written preludes and the
Lean-core table are in addition tested against Lean as above (T2's prelude and table by `harness/eval_t2`).

## 6. What is outside every check

- **HOL4's kernel, Poly/ML, the hardware.** One kernel implementation checked the proofs. A trial build under HOL4's
  experimental kernel (`bin/build --expk`) showed that the scripts are not kernel-agnostic (tactics such as `metis_tac` depend on
  term ordering), so this cross-check would need proof repairs; no proof was exported to an independent checker (OpenTheory).
- **The scan is a text scan.** It forbids every route found by the audit of section 3; a route nobody found would not be forbidden.
  The closed-world layer (3) is what limits this: a script cannot name a structure outside the allow-list.
- **The verifier's machine**: `verify.sh` trusts the directory it runs in, `PATH`, `python3`, `sha256sum`, and GitHub for the two
  tool repositories (checked out by commit hash).
- **The set theory is a hypothesis**, as in Lean: every theorem starts with `CL_SetTheory L ==>` (or `IndLib L`). The statements
  say nothing unless such an `L` exists, which HOL cannot prove (extensionality, pairing, union, power set, regularity, replacement and an ω-chain of
  Grothendieck universes; choice comes from HOL's logic, as it comes from Lean's in con-leche).
