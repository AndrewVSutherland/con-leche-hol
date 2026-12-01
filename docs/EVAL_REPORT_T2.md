# EVAL_REPORT_T2 — computable trusted T2 definitions: Lean `#eval` vs HOL4 `EVAL`

**Result: 0 mismatches.** 43,247 cases in 286 golden files: 270 trusted `def`s (flag S, all computable ones; 270 of 433) + 3 calibration groups for the opaque hashes
+ 13 probe groups for the Lean-core→HOL table `harness/t2/coremap.py`. `sh harness/eval_t2/run.sh` → `ALL EQUAL`, exit 0
(about 3 min; part of `verify.sh` for T2; 16 HOL processes, 4 at a time, at most 5.3 GB each). Per-function table: `harness/eval_t2/RESULT.txt` (rows: `last_rows.tsv`).
Lean 4.36.0, con-leche `4d39834`; HOL4 Trindemossen 2. Regenerate Lean's side: `LEAN=<con-leche checkout> sh harness/eval_t2/regen.sh` (~1 min).

## Method
Lean (`harness/eval_t2/*.lean`, one `lake env lean --run`): the real `ConLeche` functions are applied to the inputs; the call and Lean's result are printed as S-expressions
(constructors by name, `(rec fields)`, `[a b]`, `(pair a b)`, `none/(some a)`, strings, `@E12` = pooled Expr, `@V3` = pooled Env, function arguments as data:
`(envfind @V3)`, `(tbl [(pair k v)] d)`…). HOL (`eval.sml`): decode each argument type-directed at the constant's domain type, `EVAL`, print the normal form in the same grammar,
compare strings (60 s timeout per case; none occurred). `Decidable` for the 4 quantifier-free Prop definitions (`Expr.fvarsBelow/WScoped`, `Term.bvarsBelow`, `Verify.PinCopy`) is
supplied by instances written in `CasesProp.lean` (proof-carrying `isTrue/isFalse`, so `decide` = the Prop's truth value).
**Test-side (untrusted) EVAL helpers, all in `eval.sml`:** (a) a model of Lean's 3 opaque functions (`mixHash` = lean.h `lean_uint64_mix_hash`; `String.hash` = MurmurHash64A seed 11 over UTF-8;
`natBigHash` = native/nat_hash.c) installed as oracle rules — they are calibrated against Lean on 163 values (`CL_mixHash`, `CL_String_hash`, `CL_natBigHash`: all equal), so the evaluated
`Expr.data/hash/bvarB/…` values are *modulo those 3 constants*, which is what trusted_t2 leaves uninterpreted; (b) `CL_Expr_data`'s clauses rewritten into a `let`-shared form (kernel-proved equal to the
original; EVAL is exponential otherwise) with a memoising conversion, callers re-added; (c) `arithmeticTheory.DIV_0/MOD_0` (`k DIV 0 = 0`, `k MOD 0 = k`, as Lean), `listTheory.ZIP_def`, injectivity of every `CL_` datatype, `*_component_equality` for the 6 records.
Word literals are printed mod 2^n (`n2w 2^64` is the literal `18446744073709551616w` = 0).

## Inputs and provenance (`golden/pool.tsv`, `provenance.tsv`: every pooled value has a one-line origin)
- **Real, from `tests/e2e`**: the checker's own parser (`Frontend.parseBytes`) read 586 of the 612 `.ndjson` files (25,496 declarations; the 26 others are deliberately malformed and are parse errors,
  the `.gz` files are skipped). Pool of 389 Exprs: 270 real (types, values, recursor rules of declarations ≤300 nodes, stride-sampled by size class; 162 of them paired with an environment), 48 real subterms.
  16 environments = `declStep` fold of `preparePrelude`(file) — prelude pins of `pins/leanprover-lean4-v4.36.0.prelude.ndjson` + the file, taken as far as the fold accepts —
  from `prop_proj, and_rec_def, indexed_vec, direct_fix_struct_proj, ctor_sc_{nat,struct_eta,unit_like}, eta_partial_ctor, eta_prop_struct, corner_punit_unit_eta, direct_fix_{nat,term}, corner_andpin_std,
  corner_nestind_f13_listrose, direct_sum_option, direct_idx_eq` (structure tables, Nat/String literals, eta, unit-like, nested, And pin). ConstantInfo/RecRule/ProjTable/ProjEntry/IndCaps inputs are the
  checker's own values from those environments. `tests/ConLecheTests/*.lean` hold only `#guard`s on hand-built terms, no data files: not drawn.
- **Random** (LCG seed 20260101 / 424242): 53 Exprs (depth ≤5, all 10 constructors, big literals), random `Term`s (all 11 constructors).
- **Hand-made**, tagged `hand:` in `provenance.tsv`, for branches no test reaches: `bvar` 40000/32767/32766 and `fvar` 40000 (15-bit saturation `satSucc/satPred`), closed lam chains, `lit` 0/2^64−1/2^64 (`natBigHash`
  branch)/""/non-ASCII, `Nat.succ 3`, `Nat.add 3 4`, … ; level grids (imax/max/params, 29), name lists (incl. `α`, `num`), `PropWhen`/valuation tables, words 0/1/2^15/2^16/2^32/2^63/2^64−1,
  `Nat` 0..2^100 (subtraction below 0, div/mod by 0, big shifts), lists of unequal length, indices past the end.
- Per-function input counts are capped at 420 (deterministic stride over the cross product); `Env.findProj?/findTable?` are enumerated per table (`numFields−1, numFields, numFields+1`), so that `i = numFields` is always among the inputs.

## Evaluated (function: #cases; every row 0 mismatches; full list `RESULT.txt`)
Group: #functions / #cases. Kernel/Basis 72/3040 (constants, BasisDSL builders, `atLps`); Kernel/CoreDefs 67/12263 (`natOpResult`, `*TyOk`, eta/iota/proj helpers, `iotaNoCert`, `litToCtorIfNat`, `projGuardRows`, `recFireComparands`, …);
Kernel/Env 6/1460; Kernel/Expr 23/2808 (`packData`…`Expr.data/hash/bvarBRaw`, word helpers); Kernel/ExprOps 23/8098 (lift/instantiate/abstract, `bvarB`, `bvarBoundGo`, strip/peel); Kernel/Level 21/4928 (`leq`, `isEquiv`,
`simplify`, `subst`, `byCases`, `imaxRules`, `instantiateLevelParams`); Kernel/PropRead 14/3574; Kernel/PropWhen 5/118; Kernel/Name 2/537; Kernel/MixHash 1/49; Kernel/Inductives 1/420; Model/Env 3/651;
Term/* 7/676; Semantics/* 3/222; Rules/Rel 1/1; Verify/* 21/3018 (`denote`, `pinVal`, `PinCopy`, `openRev`, `projTele`, `WScoped`, `fvarsBelow`, …); hash-model calibration 3/163; probes 13/1221.

## Not evaluable (163 of the 433 `def`s with flag S; `notevaluable.py`)
- **144 mention the set universe `V`** (`SetTheory`/`SetModel`/`Model.Rules.*Sem`, `Model.CtxOk`, `Semantics.Sat`, …): no executable model.
- **15 Prop-valued with ∀/∃/∈ over lists, environments or the model**: `Verify.BasisPinnedTT, Model.RecRuleLevels, Expr.LeavesBounded, TableHead, CtorWF, TableWF, ProjOkT, ConstWF, RuleWF, IndWF,
  Model.Rules.LeavesSub, Verify.PinLinked, RecCtorsStored, Model.Rules.Frame, NestedRead`.
- **4 `decEq` instances** (`Name/Level/Literal/Expr.decEq`): no HOL object (`=` is HOL's); their `beq` twins are evaluated. No definition is excluded for depending on a hash (modelled, above).
- Not a def: the inductive relations (`Red`, `DefEq`, …) and all `theorem`s.

## coremap.py coverage (`coverage.py`; "defs" = evaluated trusted defs that, transitively, use the entry)
- Covered by evaluated definitions *and* probed directly (`PROBE_*`: edge cases empty lists, `k` beyond length, unequal lengths, 0, 2^64−1, subtraction below 0, div/mod by 0, shifts, wrap-around):
  `FOLDR, FIND, MIN, MAX, gcd, **, DIV, MOD, word_div/mod, UInt32 xor/or/lsl/lsr, word_ls/lo, n2w, w2n, w2w, CL_Nat_land/lor/xor/shiftLeft/shiftRight, TAKE, EVERY, MEM, LENGTH, MAP, CL_List_getD, COUNT_LIST, REVERSE, NULL, ++, oEL,
  OPTION_MAP, IS_SOME, FST/SND, FEMPTY, |+ and FLOOKUP (`Expr.bvarBoundGo`: finite map vs Std.HashMap, compared as key-sorted lists), CL_Char_toNat, mixHash, String.hash`, `ALL_DISTINCT` (`PinCopy`).
- **Probe only (still uncovered by any evaluable trusted def)**: `ZIP`, `FOLDL`, `DROP` — their only users are Prop/`V` definitions (`Model.Rules.DefEqListSem`, `Model.Env.Laws`). Probes: `ZIP` incl. unequal lengths
  (truncates like Lean once `ZIP_def` is in the compset), `FOLDL` non-commutative, `DROP` k > length: all equal.

## Mutation sensitivity (a copy of `trusted_t2`, rebuilt, golden of the functions concerned re-run; `mutate.py`)
28 one-line semantic mutations over 9 theories (Expr, ExprOps, CoreDefs, Level, Name, MixHash, Env, Term_Const, Prelude), each rebuilt, **28/28 detected** by the golden of the function concerned (cases noticing / cases):
liftLooseBVars `>=`→`>` 14/420; instantiate1 shift 44/420; stripPis base case 142/420; getAppArgs order 28/389; hasLooseBVarB `=`→`<=` 25/420; abstract1 `k`→`k+1` 10/420; Level.eval MAX→MIN 30/132; combining 5/420; isNeverZero(imax) 10/32;
satSucc MIN→MAX 10/11; satPred 13/15; packData `f*2w`→`f*4w` 348/420; hash32 mask 6/15; bvarOfData mask 6/15; `Expr.data` lam satPred dropped 100/389; Name.hashData tag 3/117; mixHash32 constant 42/49; `Env.find?` FIND negated 420/420;
`findProj?` `i<n`→`i<=n` 47/420; natOpResult sub 29/420 and pow 16/420; Prelude: `CL_Nat_shiftRight` DIV 2→3 6/420, `CL_Nat_xor` 6/420, `CL_UInt64_max` swapped (via `Expr.data`) 57/389, `CL_List_getD` index+1 (ProjTable.entry 14/60, Term.lv 4/12);
Term.levMax FOLDR MAX→MIN 2/5; etaProjs COUNT_LIST 144/144; natLitToConstructor 5/6.
Mutating `sizeB` makes the copy fail to build (its termination proof), so it is not among the mutants.

## Mismatches
**None between a trusted definition and Lean.** What `EVAL` needs test-side (above): `k DIV 0`, `ZIP` of unequal lengths, `=` on records (record literals are `_fupd` chains),
and a shared form of `CL_Expr_data` (exponential otherwise); `Nat.shiftRight n (2^64)` is a 2^64-step recursion in HOL (same unary definition as Lean's, native in Lean): shifts > 130 are not tested.

## Caveats (what this does not show)
Evaluation covers sampled inputs, not all inputs; `V`/Prop definitions and `decEq` are untested; `Expr.data` etc. are checked modulo the 3 opaque functions; the Lean side calls the real `ConLeche` code but
Env/pool values are those the checker builds on the tests (not adversarial); `Decidable` instances of the 4 Prop defs and the 3 hash models are test code, checked only by the calibration/agreement itself.
