# EVAL_REPORT_T3 — the trusted T3 definitions evaluated against Lean

**Result: no deviation of a trusted definition from Lean.** Part of `verify.sh` (`sh harness/eval_t3/run.sh`, about 7 minutes):
12,161 cases over 27 functions and 16 whole declaration streams through `CL_Cached_checkDecls`, all equal. Optional, outside
`verify.sh`: the 41 hand-written definitions of `CLT3_Prelude` (107,943 cases, `harness/eval_prelude`) and the Lean-core translation
table of the T3 generator (36,472 cases, `harness/eval_coremap3`), all equal. Lean 4.36.0, con-leche `4d39834`, HOL4 Trindemossen 2.

Method as in T2 (`EVAL_REPORT_T2.md`): Lean runs the real `ConLeche` functions and prints call and result as S-expressions; HOL4
decodes the call, evaluates it with `EVAL`, prints the normal form in the same grammar, and the strings are compared. The three
hash functions that the trusted theories leave uninterpreted are modelled test-side, as in T2; the evaluated values are therefore
values modulo those three functions.

## What is compared (`harness/eval_t3`: per-function table `RESULT.txt`, rows `last_rows.tsv`)

- **The 21 erased-walk functions** (`liftLooseBVarsC, instantiate1C, instantiateListC, instantiateLiftC, instantiateRevRange, abstract1C,
  abstractRangeC, hasLooseBVarInC, hasLooseBVarBC, wscopedBC, leavesSubC, replaceFVarsC, replaceAppsC, substConstAllC, instLevelParams,
  targetAbsC, mentionsAnyConstC, allLevelParamsDefinedC, nestOccC, depthC, constsResolveFC`). HOL defines them by the equations Lean
  proves (`docs/check_t3/ERASED_EQUATIONS.txt`); the oracle is the ORIGINAL Lean function with its proof-carrying memo walk
  (`Erased.lean`). 8,789 cases (at most 420 per function).
- **The six entry points of the checker's 69-function core** (`whnfI, whnfCoreI, inferI, ensureSortI, defeqI, defeqEI`; `EntryPts.lean`):
  the real Lean functions run from a fresh state; value or exact error compared (not the memo tables). 3,372 cases: 72 terms over a
  12-constant environment and a 19-constant one (axioms, definitions with the hints `abbrev`, `regular 1`, `regular 2`, `opaque`, a
  theorem, proofs of one proposition, a two-level-parameter constant, a function whose type needs β to become a Π), fuel 2^62
  (`CL_checkFuel`) and 0 to 5, `eager` and `io` both ways, depths 0 and 2, about 480 pairs for definitional equality. The terms
  include λs of one to three binders applied to two to four arguments (under-, exactly and over-applied), a reduct that is again a
  redex, `let` in head position, β under binders, and level lists equal only up to `max` commutation. Errors are compared exactly
  (unknown constant, application of a non-function, loose bound variable, Nat literal without the Nat declarations, fuel exhausted).
- **Whole declaration streams** (`E2ESmall.lean`, `golden_e2e_small/`): Lean's `Cached.checkDecls .verified [] maxNatSizeDefault ds`
  and HOL's `CL_Cached_checkDecls CL_CheckMode_verified [] 134217728 ds` on 16 streams of one record each: 8 accepted (definitions
  with each reducibility hint, a λ, a universe-polymorphic definition, the theorem `∀ p : Prop, p → p` with its proof, an opaque
  constant) and 8 rejected with Lean's exact error (type mismatch in a definition and in an opaque, a loose bound variable, an
  undeclared universe parameter, a theorem whose type is not a proposition, a non-standard axiom, an ill-formed axiom type). That the
  HOL checker accepts non-empty streams also shows that the hypothesis of `CL_model_exists` is not vacuous.

Inputs: for the erased walks, the T2 pool (`harness/eval_t2/Fixtures.lean`: 270 real declarations of the 586 parseable
`tests/e2e/*.ndjson` files of con-leche, 48 real subterms, 53 random terms, hand-made boundary terms) and 16 environments that the
checker's own `declStep` builds from real files, with extra arguments made by hand per function (`Erased.lean`); `provenance.tsv`
gives the origin of every pooled value. For the entry points and the streams: hand-made terms and environments, because `EVAL`
cannot afford the real environments (below).

## Mutation sensitivity (`mutate.py`: one-line mutation of a copy of `trusted_t2` + `trusted_t3`, rebuilt, golden re-run)

| mutant | cases noticing |
|---|---|
| `liftLooseBVars` `i >= c` → `i > c` | 16 / 420 |
| `instantiate1` shift dropped | 55 / 420 |
| `depthP` projection `+1` → `+2` | 3 / 100 |
| `nestOcc` `i < hi` → `i <= hi` | 2 / 420 |
| `abstract1` `mkBvar k` → `k+1` | 3 / 420 |
| `replaceFVars` lookup dropped | 100 / 100 |
| `hasLooseBVarBC` bound `i` → `i+1` | 5 / 420 |
| `wscopedBC` `T` → `F` | 100 / 100 |
| `unfoldDefinitionI` level-count test negated | 218 / 3,372 |
| `betaPeelI` index step `i+1` → `i+2` | 195 / 3,372 |
| `betaPeelI` over-application `mkAppRange … (LENGTH args)` → `(LENGTH args - 1)` | 195 / 3,372 |
| `isEquivLM` shortcut `l = r ⇒ SOME T` → `SOME F` | 66 / 3,372 |

12 of 12 detected. Mutations inside the bodies of the core (`*_open`) cannot be used: the mutated copy does not build, because the
derived Lean equations (`CL_Cached_<f>_def`) no longer follow.

## What is not evaluated

- **Inductive declarations, and streams whose records depend on each other.** `EVAL` works stage by stage on the first prelude block
  (`Eq`: block, constructors, positivity, recursor generation each take seconds) but does not finish the composed `declStep` on it
  (more than 28 minutes), nor on streams of two dependent records (more than 300 s). So iota reduction, projections, structure eta,
  unit-like types and Nat literals with their basis declarations are not reached by any input; neither are the about 1,000 other
  computable T3 definitions one by one (positivity, block shapes, recursor generation, installation, pins), except through the stages
  above. A faster evaluator (`cv_eval`) would be the way to run real streams.
- Prop-valued and set-universe definitions and `decEq` instances: no executable model (as in T2).
- `xs[i]` out of range (Lean needs a proof of `i < size`: there is no Lean value to compare with).

## Test-side evaluation rules (kernel-proved, in `eval.sml`; nothing in the trusted theories)

`EVAL` needs help in three places: `idx = FEMPTY` (Lean's `isEmpty`) is not decided on `|+` chains (a rule from
`finite_mapTheory.NOT_EQ_FEMPTY_FUPDATE`); a numeral does not match a `SUC k` pattern in the 20 definitions whose completed clauses also
match constructors (a conversion `n = SUC (n - 1)` with the definition's own clauses); record literals are `fupd` chains on `ARB` and
are not matched by constructor patterns (per-field equations).

## The hand-written prelude and the Lean-core table (optional checks)

- `harness/eval_prelude`: each of the 41 definitions of `CLT3_Prelude` (transcribed by hand from Lean core: `Except` and `StateT`
  operations, `mapM`, `forM`, `filterMapM`, `foldlM`, list functions, `HashMap.getD`, `Nat.log2`, `toDigits`, `repr`,
  `String.intercalate`, the `Char` and `Lean.is*` predicates) against the Lean function it transcribes, at the types the checker uses:
  107,943 cases, all equal. The seven character predicates are compared on every code point of the ranges they mention and proved
  constant elsewhere (seven HOL theorems; Lean checks the same on all other scalar values). 17 of 17 one-line mutations of a copy are
  detected. See its `README.md`.
- `harness/eval_coremap3`: the HOL term that the generator's table (`harness/t3/coremap3.py`) produces for each of the 74 Lean core
  constants it adds (`Array.set!` as `LUPDATE`, `xs[i]` as `EL`, `Char.ofNat`, `String.length` as `LENGTH`, hash maps and sets as
  finite maps, `≤` and `<` at `Nat`, `Int`, `UInt32`, `UInt64`, …), taken from the generator on a real occurrence, against the Lean
  function on edge cases (indices at and beyond the length and above 2^32 and 2^64, the surrogate gap and 0x110000 for `Char.ofNat`,
  multi-byte characters, keys with equal hashes, repeated insertions): 113 probe rows, 36,472 cases, all equal; 37 of 37 deliberately
  wrong translations are noticed. See its `README.md`.

## Caveats

Sampled inputs only; hand-made environments for the core; the oracle for the core is Lean's value or error, not its memo state; the
erased walks are compared on the T2 pool, not adversarially; the hash model is test code, calibrated against Lean in T2.
