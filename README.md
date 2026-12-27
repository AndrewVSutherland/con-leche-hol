# con-leche-hol

A machine-checked proof, in **HOL4**, that the Lean 4 kernel checker [con-leche](https://github.com/leanprover/con-leche) is
consistent: every stream of declarations it accepts has a model in set theory, and no stream it accepts contains a constant of type
`False`.

con-leche proves this about itself, in Lean. This repository proves the same theorems again in a different proof assistant, with a
different logic and an independent kernel (HOL4: classical higher-order logic, an LCF-style kernel on Poly/ML), about the same
checker. The HOL4 definitions of the checker and of what a model is are a mechanical translation of Lean's elaborated declarations
(the translator is included and can be rerun); the proofs are HOL4 proofs. A flaw in Lean's kernel, or a proof step that Lean
accepted by mistake, would have to be matched by an independent flaw in HOL4 for both proofs to go through.

The proof was produced by AI agents; see [How this proof was made](#how-this-proof-was-made).

## The Lean proof this is adapted from

> Joachim Breitner (Lean FRO). *con-leche — a CONsistent LEan CHEcker.* Lean 4 development, Apache-2.0.
> https://github.com/leanprover/con-leche, commit `4d3983423b57b7aa127118e1677517e5b40b959e` (2026-11-26).
> Proof overview: *The con-leche proof idea*, `whitepaper/` in that repository.

```bibtex
@misc{con-leche,
  author       = {Joachim Breitner},
  title        = {con-leche: a {CON}sistent {LE}an {CHE}cker},
  howpublished = {\url{https://github.com/leanprover/con-leche}},
  note         = {Lean 4 development, commit 4d3983423b57b7aa127118e1677517e5b40b959e},
  year         = {2026}
}
```

Every trusted HOL4 definition and statement here is a translation of a con-leche declaration and carries a comment naming it and
its source lines; the proofs follow the structure of the Lean proofs (one group of HOL4 theories per Lean file, named after it).
Lean 4.36.0; HOL4 `trindemossen-2` (commit `bdc6917`); Poly/ML 5.9.2.

## What is proved

Each statement below is a theorem of HOL4 with no hypotheses, no oracles and no axioms beyond HOL4's four standard ones. As in
Lean, the set theory is a hypothesis of every statement: `L` is any structure satisfying `CL_SetTheory` (extensionality, pairing,
union, power set, regularity, replacement, and an ω-chain of Grothendieck universes). HOL4 does not, and cannot, prove that such a
structure exists.

| tier | HOL4 theorem | Lean | in words |
|---|---|---|---|
| T1 | `model_exists`, `IsModel_no_false`, `no_false_constant`, `no_empty_prop_inhabitant` | `whitepaper/Fragment/Main.lean` | for the fragment of the type theory in con-leche's whitepaper, with typing given by inductive rules: every list of declarations the rules accept has a model, and none has a constant, or a closed term, of the type of an empty proposition |
| T2 | 18 theorems `CL_Model_Rules_*` | `ConLeche/Model/Rules/Sound.lean` | the reduction, definitional-equality and inference rules of the real checker are sound in the model |
| T3 | `CL_model_exists` | `ConLeche.model_exists`, `ConLeche/Model/PureChecker.lean:30` | every stream that the checking function accepts has a model |
| T3 | `CL_Cached_block_unique` | (not a Lean theorem) | the 69 recursion equations of the checker's core have exactly one solution, so HOL4's definition of the core (by recursion on fuel) agrees with Lean's |
| T4 | `CL_IsModel_false_empty`, `CL_IsModel_eq_eqv`, `CL_IsModel_no_false_record`, `CL_IsModel_no_False_constant`, `CL_checkDecls_declaresFalse_of_constant` | `ConLeche/Semantics/IsModelBasis.lean`, `ConLeche/Semantics/NoFalse.lean` | in a model, `False` denotes the empty set and `Eq` denotes equality; an accepted stream with a constant of type `False` declares the standard `False` |
| T4 | `CL_no_False` | the last step of `ConLeche.json_no_False` | **no accepted stream has a constant of type `False`** |

```
CL_model_exists:
!L. CL_SetTheory L ==>
    (!pins maxNatSize ds.
       CL_Except_isOk (CL_Cached_checkDecls CL_CheckMode_verified pins maxNatSize ds) ==>
       (?model. CL_IsModel L model (\x. MEM x (CL_constantsOf ds))))

CL_no_False:
!L. CL_SetTheory L ==>
    (!pins maxNatSize ds.
       CL_Except_isOk (CL_Cached_checkDecls CL_CheckMode_verified pins maxNatSize ds) ==>
       (!c. MEM c (CL_constantsOf ds) ==> CL_ConstantInfo_type c = CL_Expr_const CL_falseName [] ==> F))
```

`CL_Cached_checkDecls` is con-leche's checking function on parsed declarations (`ConLeche.Cached.checkDecls`), the function every
run of the con-leche binary calls; `ds` is the stream of declarations and `CL_constantsOf ds` its constants. What each name means,
and how each Lean construct is rendered in HOL4: `STATEMENT_MAP.md` (T1), `STATEMENT_MAP_T2.md`, `STATEMENT_MAP_T3.md`,
`STATEMENT_MAP_T4.md`. The frozen statements are in `trusted*/TOP_STATEMENTS.txt`.

**Not covered.** con-leche's parser, `.olean` reader and input/output driver (Lean's `main_*` theorems, which are about runs of the
binary), the compiled binary, and Lean's own kernel. The theorems are about the function `checkDecls`.

## Checking it

```
git clone <this repository> && cd con-leche-hol
./verify.sh                            # all four tiers
./verify.sh --tier T1 --tier T2        # the first two tiers only
```

`verify.sh` needs Ubuntu 24.04 or similar, network access to GitHub, and the packages `build-essential git libgmp-dev python3
ca-certificates curl` (it installs them with `sudo apt-get` if they are missing). It then:

1. clones Poly/ML and HOL4 at the pinned commits (`versions.env`) and builds them under `$HOME/clh-tools` (about 15 minutes; reused
   by later runs);
2. copies the sources to an empty scratch directory;
3. checks the tree: hashes of the frozen trusted files, expected files only, a scan for every construct that could produce a theorem
   outside the kernel's rules;
4. builds all 2,283 theories with HOL4's `Holmake`;
5. checks each top theorem against its frozen statement (no hypotheses, alpha-equivalent to the statement parsed with the trusted
   theories only, every constant from a trusted theory, tags, axioms), compares the trusted theories as loaded with a fresh rebuild,
   and runs the evaluation tests against Lean's results.

It ends with one line per tier, `VERIFY T1: PASS` to `VERIFY T4: PASS`, and exits 0 if every check passed; the evidence (every top
theorem in full, build logs) is copied to `verify-logs-<date>/`. Time: 3 to 4 hours (3½ hours on a 16-core desktop machine, 4 hours
on a 192-core cloud server), mostly the T3 build, which proceeds along a long chain of dependent theories, so the speed of one core
matters more than the number of cores; 64 GB of memory is enough (each parallel job needs about 4 GiB; `--jobs N` sets the number).
T1 and T2 alone take about 20 minutes after the tools are built.

A record of two runs on this tree, one of them on a freshly installed Ubuntu system, is in `VERIFICATION.md`.

Further checks, each optional and each runnable from a clean clone (details in `harness/README.md`):

- `bash harness/selftest/run.sh` runs `verify.sh` on 27 small planted trees (forged theorems, a shadowed trusted theory, a build
  hook, cheats, and an honest control) and checks that each gets the expected verdict from the expected check.
- `sh harness/regen_check.sh <con-leche checkout>` reruns the Lean exporters and the translator and checks that the trusted theories
  of T2, T3 and T4 are byte-identical to what they produce from Lean (needs con-leche at the commit above, built with `lake build`).
- `sh harness/eval_prelude/run.sh` compares each of the 41 hand-written definitions of the T3 prelude (Lean core functions the
  checker uses) with the Lean functions, on 107,943 inputs.
- `sh harness/eval_coremap3/run.sh` probes the table by which the translator renders Lean core functions in HOL4 (`Array.set!`,
  `xs[i]`, `Char.ofNat`, `String.length`, hash maps and sets, `<` at each type, …) against Lean, on 36,472 edge cases.

## How this proof was made

This proof was produced by AI agents; Andrew V. Sutherland directed the work.

- **Port of the proof (27–30 November 2026).** An orchestrating agent, Claude Fable 5.2 running in the Lor harness, planned the port and directed
  a team of agents. Two further Claude Fable 5.2 agents wrote the trusted definitions and the Lean-to-HOL4 translator. Worker agents
  wrote the proof scripts: GPT-6.2 Sol closed 7,993 of the 8,397 declarations proved this way; Claude Sonnet 5.5, Claude
  Opus 5.5 and Claude Fable 5.2 took over the tasks it did not close. Before the trusted theories of T1–T3 were frozen they were
  audited blind by AI agents, including models from multiple vendors (Claude Fable 5.2, GPT-6.2 Astra, Gemini-4 Carbon).
- **Verification and release (30 November – 1 December 2026).** Claude Fable 5.2 and then Claude Opus 5.5, in Claude Code, ran the
  verification end to end, hardened `verify.sh` and wrote its self-test, proved tier T4 (`CL_no_False`) and the T1 corollaries,
  added evaluation tests, revised the documentation and prepared this release.

The proof scripts need no human review: HOL4's kernel checks every step, and `verify.sh` treats the scripts as possibly adversarial
programs. What a reader must check is the trusted part: the frozen definitions and statements in `trusted*/` and the translator's
rules, set out for that purpose in `STATEMENT_MAP*.md`. These were written and audited by AI agents. con-leche's own Lean proof was
also written by AI (its README says by Claude, under Joachim Breitner's supervision). What this repository adds is a check of the
same theorems in a different logic by an independent kernel.

## How much to trust it

`docs/TRUST_MODEL.md` says exactly what a `PASS` rests on. In short:

- **Checked mechanically**: that the theorems follow in HOL4 from the frozen definitions (`trusted*/`, hash-pinned). The 2,141 proof
  scripts (346,000 lines) are not trusted; `verify.sh` treats them as possibly adversarial programs (`harness/selftest`).
- **What ties the HOL4 statements to Lean**: 125 of the 127 trusted theories of T2–T4 are the translator's output on Lean's
  elaborated terms, reproducibly; the HOL4 definitions agree with Lean on about 250,000 evaluated inputs (`docs/EVAL_REPORT*.md`),
  including whole small declaration streams, every hand-written definition and every entry of the translator's table for T3; the
  rest is reading (`STATEMENT_MAP*.md`). The translator's rules are trusted; the 15 trusted theories of T1 are written by hand and
  compared with the Lean source by evaluation and, for the 43 typing rules, rule by rule.
- **Known limits**: one HOL4 kernel checked the proofs (the scripts do not run unchanged under HOL4's experimental kernel, and no proof
  was exported to an independent checker); the checker was evaluated end to end in HOL4 on small streams only, without inductive
  types (`docs/EVAL_REPORT_T3.md`).

## Layout

| path | content |
|---|---|
| `trusted/`, `trusted_t2/`, `trusted_t3/`, `trusted_t4/` | frozen definitions and top statements of each tier (`FROZEN.sha256`, `TOP_STATEMENTS.txt`) |
| `fragment/`, `rules/`, `checker/`, `consistency/` | proof scripts of T1, T2, T3, T4 (not trusted) |
| `verify.sh`, `versions.env` | the verification script and the pinned tool versions |
| `harness/` | the checkers used by `verify.sh`, the self-test, the translator and Lean exporters, the evaluation tests |
| `STATEMENT_MAP*.md` | Lean ↔ HOL4, declaration by declaration, with the encoding decisions |
| `docs/` | trust model, evaluation reports, recorded checks of the trusted text (`check*/`), Lean names and signatures, evidence of the verification run (`verify/`) |

## Licence

MIT (`LICENSE`). The translated definitions and statements derive from con-leche, which is Apache-2.0: see `NOTICE` and
`licenses/con-leche-Apache-2.0.txt`.
