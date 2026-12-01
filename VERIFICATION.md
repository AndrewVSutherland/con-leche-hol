# Verification record

A run of `./verify.sh` on this tree, and of the optional checks. What `PASS` means and what it rests on: `docs/TRUST_MODEL.md`.

## `./verify.sh`, all tiers

On a 16-core machine (AMD Ryzen AI Max+ 395, 125 GiB of memory, Pop!_OS 24.04), `--jobs 20`, from a copy of this tree in an empty
directory and with an empty tool prefix, so that Poly/ML and HOL4 were cloned from their upstream repositories at the pinned commits
and built in the same run (`README.md`, this file and `docs/verify/` were written after the run; nothing else changed).
Started 2026-12-01 12:15 UTC, finished 15:50 UTC (3 h 35 min; other jobs shared the machine for part of it), exit status 0.

```
VERIFY T1: PASS
VERIFY T2: PASS
VERIFY T3: PASS
VERIFY T4: PASS
```

| | T1 | T2 | T3 | T4 |
|---|---|---|---|---|
| scripts checked by `tree` and scanned | 183 | 228 | 2,090 | 2,100 |
| theories built in the tier's own directories | 15 + 168 | 68 + 160 | 58 + 1,804 | 1 + 9 |
| top theorems (each: found, no hypotheses, statement, origin of constants, tags) | 4 | 18 | 2 | 7 |
| statements also compared with a term built without the parser | `model_exists` | — | `CL_model_exists` | `CL_no_False`, `CL_no_False_of_declaresFalse` |
| theories in the ancestry; axioms | 227; HOL4's 4 | 281; 4 | 2,142; 4 | 2,150; 4 |
| definitions and theorems in the ancestry, all tagged `DISK_THM` only | 8,081 | 9,438 | 21,826 | 21,863 |
| trusted theories compared with a fresh rebuild (entries) | 15 (594) | 68 (1,027) | 126 (3,169) | 127 (3,178) |
| evaluation against Lean: cases, mismatches | 50,505, 0 | 43,247, 0 | 12,161 + 16 streams, 0 | — |

The build of `checker/` (1,804 theories) took 9,480 s. `docs/verify/` holds the summary of the run
(`verify.summary.txt`) and, for each tier, the evidence of every top theorem: its statement in full (pretty-printed and with every
constant qualified by its theory), each check, the defining theories of its constants, the axioms of its ancestry and the kernel
version (`verify.top-T1.txt` … `verify.top-T4.txt`).

To compare a run of your own with this one: the line `trusted-objects` of the summary gives the sha256 of the sorted raw dump of
every axiom, definition and theorem of the trusted theories. Four separate builds gave the same values. In this run:

| tier | sha256 |
|---|---|
| T1 | `6d3dd4ea1c8dcac259d5a14bc4162f7239e051cdf3f472016841b9e83760731a` |
| T2 | `7fa55de9748400228e13df635a6f93d8969f8102eac7c73bd017e903db960951` |
| T3 | `d6f5c49a3fb4bc207ccd7ad11c152ead0787f75e2f2efa84c80bb5ab2370cfaa` |
| T4 | `807ca470478ef9f9b0f181175312928004f25efb3407d1ab535e86f397ab16da` |

## Optional checks

On a copy of this tree (outputs in `docs/verify/optional.*.txt`):

| check | result |
|---|---|
| `bash harness/selftest/run.sh` | 27 of 27 planted trees get the expected verdict from the expected check |
| `sh harness/regen_check.sh <con-leche checkout>` | the Lean exporters' output and every generated file of `trusted_t2/`, `trusted_t3/`, `trusted_t4/` are byte-identical to what Lean 4.36.0 and the translator produce from con-leche `4d39834`; the 21 erased equations re-check with the axioms `propext`, `Classical.choice`, `Quot.sound` |
| `sh harness/eval_prelude/run.sh` | 107,943 cases over the 41 hand-written definitions of `CLT3_Prelude`, all equal to Lean |
| `sh harness/eval_coremap3/run.sh`, `sanity.sh` | 36,472 probes of the translator's Lean-core table for T3, all equal to Lean; 37 of 37 wrong translations noticed |
| `python3 harness/check_rules.py …` | the 43 typing rules of T1 agree with the Lean constructors |

## Also checked

- The pinned tool commits are the upstream release tags: `v5.9.2` of github.com/polyml/polyml and `trindemossen-2` of
  github.com/HOL-Theorem-Prover/HOL.
- con-leche at `4d39834` builds with Lean 4.36.0 (`lake build`).
- HOL4's experimental kernel (`bin/build --expk`): the trusted theories build, but the proof scripts stop at one tactic failure in T1
  (`Frag_Sound_5`, a `metis_tac` step) and one in T2 (`CL_Verify_Denote_Depth_2`): the scripts are not kernel-agnostic, so this
  second kernel does not check the proofs. No disagreement between the kernels was observed.
