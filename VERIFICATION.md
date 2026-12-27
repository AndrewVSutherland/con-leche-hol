# Verification record

Two runs of `./verify.sh` on this tree, and of the optional checks. What `PASS` means and what it rests on: `docs/TRUST_MODEL.md`.

Since the runs, `README.md`, this file and `docs/verify/` have been written, and `verify.sh` now sorts the dumps it hashes for the
`trusted-objects` check bytewise (see the end of the first section; the self-test, rerun with it, still gives 27 of 27); nothing else
changed.

## `./verify.sh`, all tiers

**First run.** On a 16-core machine (AMD Ryzen AI Max+ 395, 125 GiB of memory, Pop!_OS 24.04), `--jobs 20`, from a copy of this
tree in an empty directory and with an empty tool prefix, so that Poly/ML and HOL4 were cloned from their upstream repositories at the
pinned commits and built in the same run. Started 2026-12-01 12:15 UTC, finished 15:50 UTC (3 h 35 min; other jobs shared the
machine for part of it), exit status 0.

**Second run, on a fresh system.** In a new `ubuntu:24.04` container (LXD, Ubuntu 24.04.5) on an AWS `c7a.48xlarge` (192 cores,
369 GiB of memory), as the image's default user: the release tarball of this tree unpacked in an empty home directory and
`./verify.sh` run with no options. The image had `git`, `python3`, `curl` and `ca-certificates` but not `build-essential` or
`libgmp-dev`, which `verify.sh` installed with `sudo apt-get`; it then cloned and built Poly/ML and HOL4. Started 2026-12-01 21:41
UTC, finished 2026-12-02 01:43 UTC (4 h 03 min), exit status 0. Every number in the table below is the same in both runs.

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

The build of `checker/` (1,804 theories) took 9,480 s in the first run and 10,203 s in the second. `docs/verify/` holds the summary
of each run (`verify.summary.txt`, `fresh-vm.summary.txt`) and, for each tier of the first run, the evidence of every top theorem:
its statement in full (pretty-printed and with every constant qualified by its theory), each check, the defining theories of its
constants, the axioms of its ancestry and the kernel version (`verify.top-T1.txt` … `verify.top-T4.txt`).

To compare a run of your own with these: the line `trusted-objects` of the summary gives the sha256 of the raw dump of every axiom,
definition and theorem of the trusted theories, sorted bytewise. Five builds, on two different machines, gave the same dumps:

| tier | sha256 |
|---|---|
| T1 | `c09daa331fdd3b0bd4baf64d07291c930a68320b1d978d803a183475540e6841` |
| T2 | `df2606fd2d148c3b06910602e140131d629caf1a4c72451b25c08e077bdbb104` |
| T3 | `5a078378f7b6fa5bddf7f539a894a565681dde602279237354596664269f4b2c` |
| T4 | `ef184634b7def174f24fae794aac5558b27212ff20d92ed4cdae6a41c85ba0cc` |

Both runs used an earlier `verify.sh` that sorted the dumps in the order of the machine's locale. The second run (locale `C.UTF-8`)
printed the values above; the first (`en_US.UTF-8`) printed other values for the same dumps (T1 `6d3dd4ea…`, T2 `7fa55de9…`, T3
`d6f5c49a…`, T4 `807ca470…`, in `verify.summary.txt`), which bytewise sorting of its dumps turns into the values above.
With the present `verify.sh`, a run of tiers T1 and T2 on the first machine on 2026-12-27 (locale `en_US.UTF-8`; both `PASS`)
printed the T1 and T2 values above, and the self-test gave 27 of 27.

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
