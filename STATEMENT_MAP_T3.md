# STATEMENT_MAP_T3 — `ConLeche.model_exists` (the real checker): Lean ↔ HOL4

Lean: `ConLeche/Model/PureChecker.lean:30-39` (commit 4d39834). HOL4: `trusted_t3/` — `CLT3_Prelude` (hand-written) + 57 generated
theories `CLT3_<Lean path>` (14303 lines) on top of the **unchanged** `trusted_t2/`; `trusted_t3/TOP_STATEMENTS.txt` (the statement, and one
secondary statement). Pairing: `docs/check_t3/pairing.tsv`. Regenerate and compare: `sh harness/regen_check.sh <con-leche checkout>`; the other files of `docs/check_t3/` record checks of the trusted text.
Everything in STATEMENT_MAP_T2.md still holds (names `CL_…`, `[SetTheory V]` as the hypothesis `CL_SetTheory L`, records, `==` as `=`, finite
maps, uninterpreted hashes, `Char`); this file lists what T3 adds.

## The statement
```
!L. CL_SetTheory L ==>
    (!pins maxNatSize ds.
       CL_Except_isOk (CL_Cached_checkDecls CL_CheckMode_verified pins maxNatSize ds) ==>
       (?model. CL_IsModel L model (\x. MEM x (CL_constantsOf ds))))
```
`ds : Array Declaration` is a list (`ds.toList` is `ds`); `(· ∈ constantsOf ds.toList)` is the λ-abstraction shown.

## READ FIRST — two things are not transcriptions

### 1. The proof-carrying memo walks (`Cached/ExprOpsC.lean`, `Cached.constsResolveFXP`) are replaced by 21 Lean-proved equations
In Lean a walk has type `Squash ({ r // r = fP args } × Memo)` and is consumed only by `resTerm`, `resBool`, `resNat`, for which the source proves
`resTerm_eq`, `resBool_eq`, `resNat_eq : resX s = c` (ExprOpsC.lean:128, 1392, 1907). For each of the 21 consumers below, **Lean proves** the unfolding
equation with every `resX c M s` replaced by `c` (theorem `f.eq_erased`, added to the environment and so checked by Lean's kernel; axioms
`propext`, `Classical.choice`, `Quot.sound` only). HOL defines the consumer by that equation and transcribes the specification `fP` literally.
- The Lean proofs are in the repository: `harness/t3/Erasure.lean` (one command `erased_eq f` per consumer; 60 lines of metaprogram build the
  statement, prove it with `simp only [resTerm_eq, resBool_eq, resNat_eq]` and print it). Re-check:
  `cd <Lean checkout> && lake env lean <repo>/harness/t3/Erasure.lean` — output kept in `docs/check_t3/ERASED_EQUATIONS.txt` (the 21 statements).
  `harness/t3/Export.lean` runs the same construction and exports those statements to the generator.
- Consequence: 89 Lean declarations of the closure have **no HOL counterpart** (the walks `…XP`, the entry and table types `PEnt/NEnt/BEnt/HTab/…`,
  `MemoXP.shared`, `withAddr`, `withExcl`, `ptrDec`, `pkey`, …; list with reason in `docs/check_t3/COVERAGE.txt`). After the replacement no
  transcribed declaration mentions `Squash`, `Subtype`, `Quotient.lift`, `withPtrAddr`, `withPtrEq` or `USize` (checked on the export).

| consumer | Lean theorem (in `harness/t3/Erasure.lean`) | source | HOL |
|---|---|---|---|
| `Cached.constsResolveFC` | `Cached.constsResolveFC.eq_erased` | Cached/StateC.lean:666 | `CL_Cached_constsResolveFC_def` in `CLT3_Cached_StateC` |
| `Expr.instLevelParams` | `Expr.instLevelParams.eq_erased` | Cached/ExprOpsC.lean:1173 | `CL_Expr_instLevelParams_def` in `CLT3_Cached_ExprOpsC` |
| `Expr.instantiate1C` | `Expr.instantiate1C.eq_erased` | Cached/ExprOpsC.lean:486 | `CL_Expr_instantiate1C_def` in `CLT3_Cached_ExprOpsC` |
| `Expr.instantiateRevRange` | `Expr.instantiateRevRange.eq_erased` | Cached/ExprOpsC.lean:780 | `CL_Expr_instantiateRevRange_def` in `CLT3_Cached_ExprOpsC` |
| `Expr.instantiateListC` | `Expr.instantiateListC.eq_erased` | Cached/ExprOpsC.lean:630 | `CL_Expr_instantiateListC_def` in `CLT3_Cached_ExprOpsC` |
| `Expr.leavesSubC` | `Expr.leavesSubC.eq_erased` | Cached/ExprOpsC.lean:2116 | `CL_Expr_leavesSubC_def` in `CLT3_Cached_ExprOpsC` |
| `Expr.wscopedBC` | `Expr.wscopedBC.eq_erased` | Cached/ExprOpsC.lean:1492 | `CL_Expr_wscopedBC_def` in `CLT3_Cached_ExprOpsC` |
| `Expr.hasLooseBVarInC` | `Expr.hasLooseBVarInC.eq_erased` | Cached/ExprOpsC.lean:1686 | `CL_Expr_hasLooseBVarInC_def` in `CLT3_Cached_ExprOpsC` |
| `Expr.hasLooseBVarBC` | `Expr.hasLooseBVarBC.eq_erased` | Cached/ExprOpsC.lean:1587 | `CL_Expr_hasLooseBVarBC_def` in `CLT3_Cached_ExprOpsC` |
| `Expr.abstractRangeC` | `Expr.abstractRangeC.eq_erased` | Cached/ExprOpsC.lean:927 | `CL_Expr_abstractRangeC_def` in `CLT3_Cached_ExprOpsC` |
| `Expr.abstract1C` | `Expr.abstract1C.eq_erased` | Cached/ExprOpsC.lean:858 | `CL_Expr_abstract1C_def` in `CLT3_Cached_ExprOpsC` |
| `Expr.mentionsAnyConstC` | `Expr.mentionsAnyConstC.eq_erased` | Cached/ExprOpsC.lean:1841 | `CL_Expr_mentionsAnyConstC_def` in `CLT3_Cached_ExprOpsC` |
| `Expr.allLevelParamsDefinedC` | `Expr.allLevelParamsDefinedC.eq_erased` | Cached/ExprOpsC.lean:2409 | `CL_Expr_allLevelParamsDefinedC_def` in `CLT3_Cached_ExprOpsC` |
| `Expr.substConstAllC` | `Expr.substConstAllC.eq_erased` | Cached/ExprOpsC.lean:1236 | `CL_Expr_substConstAllC_def` in `CLT3_Cached_ExprOpsC` |
| `Expr.instantiateLiftC` | `Expr.instantiateLiftC.eq_erased` | Cached/ExprOpsC.lean:417 | `CL_Expr_instantiateLiftC_def` in `CLT3_Cached_ExprOpsC` |
| `Expr.liftLooseBVarsC` | `Expr.liftLooseBVarsC.eq_erased` | Cached/ExprOpsC.lean:325 | `CL_Expr_liftLooseBVarsC_def` in `CLT3_Cached_ExprOpsC` |
| `Expr.replaceFVarsC` | `Expr.replaceFVarsC.eq_erased` | Cached/ExprOpsC.lean:1004 | `CL_Expr_replaceFVarsC_def` in `CLT3_Cached_ExprOpsC` |
| `Expr.nestOccC` | `Expr.nestOccC.eq_erased` | Cached/ExprOpsC.lean:1768 | `CL_Expr_nestOccC_def` in `CLT3_Cached_ExprOpsC` |
| `Expr.replaceAppsC` | `Expr.replaceAppsC.eq_erased` | Cached/IndPositivity.lean:117 | `CL_Expr_replaceAppsC_def` in `CLT3_Cached_IndPositivity` |
| `Expr.depthC` | `Expr.depthC.eq_erased` | Cached/ExprOpsC.lean:1951 | `CL_Expr_depthC_def` in `CLT3_Cached_ExprOpsC` |
| `Expr.targetAbsC` | `Expr.targetAbsC.eq_erased` | Cached/ExprOpsC.lean:1094 | `CL_Expr_targetAbsC_def` in `CLT3_Cached_ExprOpsC` |

### 2. The checker's mutual block (69 functions, `Cached/CoreC.lean:444-2027`) is defined differently; its 69 Lean equations are derived theorems
Lean defines the block by well-founded recursion on `(lv, tag, n, m)`; `lv` is fuel (the five entry points `whnfCoreI`, `whnfI`, `inferI`,
`defeqI`, `defeqEI` are `| 0, … => throw (.internal "fuel exhausted: …") | lv + 1, … => body at lv`). A direct HOL `Definition` of 69 mutually
recursive functions is not practical (measured: 13 functions 63 s, 21 functions 222 s). `CLT3_Cached_CoreC` instead contains
1. scaffolding: the record `CL_Cached_Knot` of the five entry points, an *open* definition `CL_Cached_fI_open KK …` per non-entry member (Lean's body
   with entry-point calls read from `KK` and member calls to `g_open KK`), `CL_Cached_knot mode fe lv` by primitive recursion on the fuel, and
   `CL_Cached_fI mode fe eager lv = CL_Cached_fI_open (CL_Cached_knot mode fe lv) mode fe eager lv` (`…_viaKnot`);
2. **the 69 theorems `CL_Cached_fI_def`: Lean's unfolding equation `f.eq_def` of each member, literally** (one equation with `case`, never
   overlapping clauses), each proved by one fixed tactic. These are what to compare with the source:
   `docs/check_t3/BLOCK_EQUATIONS.md` shows, member by member, the Lean text and the derived HOL equation.
Faithfulness = (i) Lean's functions satisfy the 69 equations (Lean's `eq_def`), (ii) HOL's constants satisfy them (kernel-checked), (iii) the
equations have one solution. **(iii) is stated in HOL** as the secondary top statement `CL_Cached_block_unique` in `trusted_t3/TOP_STATEMENTS.txt`
(for all 69 functions `X_…` of the right types: if they satisfy the 69 equations then each equals the defined constant), and it is
**proved** (`checker/CL3_BlockUniqueScript.sml`; a required top theorem of T3 in `verify.sh`), by induction on the fuel `lv`, inside it
the members in Lean's tag order, inside a structurally recursive member its list or counter argument: each case rewrites both sides with
their equation and closes the calls by the induction hypothesis (the calls under `CL_StateT_bind` and `memoEI` by function extensionality).
The generator also asserts, for every call inside the block, that the fuel argument is the caller's `lv` (or the `lv` of `lv + 1`).

## Trusted set: 1134 Lean declarations (the closure of `ConLeche.model_exists`)
628 `Definition`s + 21 Lean-proved equations + 69 derived equations + 36 `Datatype`s + 1 uninterpreted constant = 755 HOL declarations;
259 are in the frozen T2 theories; 1 is the statement; 119 are erased with a reason (the 89 of §1; 30 `decEq`/`DecidableEq`/`BEq`/`Hashable`/
`ToString` instances, type abbreviations and `instInhabited….default` companions).

## Encoding decisions added by T3
| Lean | HOL4 |
|---|---|
| dependent types | only in the 89 erased declarations and in `Decidable` values; `FEnv`'s proof fields `natLit_eq`, `strLit_eq` are dropped (no binder of the statement ranges over `FEnv`); `match h : e with`, `x@p`: the hypothesis is not bound (a use would abort the generator), the alias `x` is replaced by its pattern. |
| universe levels, type parameters | type variables; `BlockPass E` is `'E CL_BlockPass`. **Monad parameters** (`{m} [Monad m] [MonadExceptOf CheckError m]`: 10 definitions and `CheckerOps m`) are instantiated at `CheckCM`, their only use in the closure. |
| `Except ε α` | `(ε, α) CL_Except` (constructors `CL_Except_error`, `CL_Except_ok`). |
| `StateT σ m α`, `CheckM`, `CheckCM` (type abbreviations) | unfolded: `CheckCM α` is `CL_Cached_CState -> (CL_CheckError, α # CL_Cached_CState) CL_Except`. |
| `do`, `←`, `pure`, `throw`, `get`, `modify`, `modifyGet` | `CL_StateT_bind m (\x. …)` (one `←` per line), `CL_StateT_pure`, `CL_StateT_throw`, `CL_StateT_get`, `CL_StateT_modify`, `CL_StateT_modifyGet`; for `Except`: `CL_Except_bind`, `CL_Except_ok`, `CL_Except_error`; `Option` keeps `case`. The operations are defined in `CLT3_Prelude` from Lean's `StateT.bind` etc. |
| memo tables `Std.HashMap`, `Std.HashSet` (32 definitions) | finite maps and sets: `FLOOKUP`, `|+`, `FEMPTY`, `CL_HashMap_getD`, `size` = `CARD (FDOM m)`, `isEmpty` = `m = FEMPTY`. **`Std.HashSet α` is the finite map `(α |-> unit)`** (finite by type, as `HashMap`; `unit` has one value, so such a map is exactly a finite set of keys): `s.contains x` = `x IN FDOM s`, `s.insert x` = `s |+ (x, ())`, `∅` = `FEMPTY` (Std: `HashSet.contains_insert`, `contains_empty`). Only `get?`, `getD`, `insert`, `∅`, `size`, `isEmpty`, `contains` occur: no fold/toList/keys, so no dependence on bucket order (T3_PLAN §c). |
| fuel | every fuel is a `num` argument or constant as in Lean (`CL_checkFuel = 2^62`, `CL_Cached_peelFuel`, …); the `fuel exhausted` clauses are present. |
| hashes | as T2 (uninterpreted `CL_mixHash`, `CL_String_hash`, `CL_natBigHash`); the second `opaque`, `Expr.hasStrLitGo` (a `partial def`), is the uninterpreted `CL_Expr_hasStrLitGo`. |
| `Array` | `list`: `push` = `SNOC`, `set!` = `LUPDATE`, `xs[i]` = `EL i xs`, `range` = `COUNT_LIST`, … |
| strings in errors and names | literal (`CL_String`): `toString n` = `CL_Nat_repr n`, `++`, `CL_String_intercalate`, `startsWith p` = `p <<= s`, `Char.ofNat/toUpper`, `Lean.isIdFirst/isIdRest` transcribed in `CLT3_Prelude`. |
| string literal in a pattern (`nativeAxiomTactic?`: `.str (.str (.str _ "_native") tac) ax`) | a variable `str1` and `if str1 = CL_Str "_native" then … else <the final catch-all row>`. |
| numeral pattern `k > 0` | `SUC (… 0)`. |
| record literal of a type whose field names occur in another record | annotated `(<| … |> : CL_Cached_ModeMemos)`; 76 constants carry their Lean type (`(CL_f : type) args = …`, list `harness/t3/annotate.txt`) because HOL would infer a more general one. |

### Why `Std.HashSet α` is a finite map and not a predicate
The predicate type `α -> bool` (`IN`, `INSERT`, `EMPTY`) also has infinite sets, which no Lean hash set denotes (with it, HOL proves
`CL_Cached_needsGo UNIV [] (CL_Expr_bvar 0) = (UNIV, [])`). The finite map `(α |-> unit)` is finite by construction, so it is used
everywhere `Std.HashSet` occurs in T3 (`docs/check_t3/HASHSET_ENCODING.txt` lists the constants concerned, with both types): `CL_Expr_hasStrLitGo` (type),
`CL_Cached_unresolvedConstsErrorLC` (`FEMPTY`), `CL_Cached_needsGo`, `CL_Cached_NeedsSt_expr`/`_names`/`_rule`/`_const`/`_table` (type), `CL_Cached_entryNeeds`
(`FEMPTY`), `CL_Cached_coneGo`, `CL_Cached_justifyWhy` (`FEMPTY`). T2 has no `HashSet` (0 occurrences in `docs/signatures_T2.txt`); `trusted_t2/` is unchanged.

## Checks (`docs/check_t3/`)
| file | what it shows |
|---|---|
| `COVERAGE.txt` | 1134/1134: 755 HOL declarations, 259 in frozen T2, 1 statement, 119 erased with reason. |
| `hol_checks.txt` | 58 theories on the 68 of T2, 2142 stored theorems, 0 oracle/axiom tags, 0 axioms, 1 new uninterpreted constant; **773/773** constants have the type computed independently from the Lean signature; 643/718 definitions (derived block equations included) equal, as stored, a second fully typed rendering (the other 75: overlapping patterns expanded by HOL); 609 variable names parse as variables; both top statements parse, closed, boolean. Loading all 126 trusted theories: 10 s (0.6 s from the heap of `harness/t3/heap`). |
| `ERASED_EQUATIONS.txt` | the 21 Lean theorems `f.eq_erased` as Lean prints them, with their axioms. |
| `BLOCK_EQUATIONS.md` | Lean source and derived HOL equation of each of the 69 block members. |
| `EVAL_CHECK.txt` | Lean `#eval` = HOL4 `EVAL` on 209 values of 6 new definitions (`Name.render`, `nativeAxiomTactic?`, `NatBinOp.ofName?/result`, `natSizeBytes`, `Display.codeEscape`, `ReducibilityHint.lt`): a seed. |
| `LAWFUL_BEQ.txt` | the 15 `BEq` instances met are lawful (Lean instance resolution). |
No relation is added by T3, so there is no rule check.

Evaluation against Lean (`docs/EVAL_REPORT_T3.md`): the 21 erased walks, the six entry points of the mutual block (3,372 cases) and
`checkDecls` on 16 whole small declaration streams; the 41 hand-written definitions of `CLT3_Prelude` against the Lean core functions
they transcribe (107,943 cases, `harness/eval_prelude/`); the 74 Lean-core entries of the generator's table (36,472 cases,
`harness/eval_coremap3/`); no mismatch. Inductive blocks and streams with dependent records are out of `EVAL`'s reach. The Lean-core
functions of `CLT3_Prelude` are transcribed by their characteristic equations (`List.mapM_cons`, `filterMapM`'s loop, …), not from Lean's
tail-recursive implementations; for five of them the evaluation compares with the implementation Lean executes.

## Theories (dependency order)
| theory | lines | Lean declarations | content |
|---|---|---|---|
| `CLT3_Prelude` | 272 | 0 | hand-written: `Except`, `StateT` operations, `mapM`/`forM`/`filterMapM`/`foldlM`, list and string functions of Lean core, `Nat.repr`, `Char` predicates |
| `CLT3_Cached_ExprNodes` | 46 | 8 | 8 Definition |
| `CLT3_Kernel_CoreDefs` | 163 | 12 | 12 Definition |
| `CLT3_Kernel_Expr` | 31 | 6 | 1 erased, 5 Definition |
| `CLT3_Kernel_Basis_Names` | 16 | 2 | 2 Definition |
| `CLT3_Kernel_ExprOps` | 106 | 8 | 8 Definition |
| `CLT3_Cached_ExprOpsC` | 746 | 64 | 45 Definition, 19 Lean-proved equation |
| `CLT3_Kernel_Error` | 14 | 2 | 1 Datatype, 1 erased |
| `CLT3_Kernel_FEnv` | 213 | 26 | 2 Datatype, 24 Definition |
| `CLT3_Cached_StateC` | 927 | 46 | 3 Datatype, 1 erased, 41 Definition, 1 Lean-proved equation |
| `CLT3_Kernel_Name` | 145 | 15 | 1 Datatype, 12 Definition, 2 erased |
| `CLT3_Kernel_Core` | 136 | 18 | 3 Datatype, 15 Definition |
| `CLT3_Kernel_Env` | 114 | 26 | 4 Datatype, 9 Definition, 13 erased |
| `CLT3_Kernel_PropRead` | 12 | 1 | 1 Definition |
| `CLT3_Cached_CoreC` | 4353 | 107 | 37 Definition, 1 Datatype, 69 derived equation |
| `CLT3_Kernel_CheckerBase` | 31 | 3 | 1 uninterpreted constant, 1 Definition, 1 Datatype |
| `CLT3_Kernel_Level` | 12 | 1 | 1 Definition |
| `CLT3_Kernel_TrustPins` | 18 | 2 | 2 Definition |
| `CLT3_Kernel_TrustAxioms` | 263 | 27 | 27 Definition |
| `CLT3_Cached_IndPass` | 149 | 3 | 3 Definition |
| `CLT3_Kernel_Inductives_FieldTele` | 12 | 1 | 1 Definition |
| `CLT3_Kernel_Inductives_Positivity` | 246 | 30 | 6 Datatype, 20 Definition, 4 erased |
| `CLT3_Kernel_Inductives_BlockShape` | 402 | 34 | 3 Datatype, 29 Definition, 2 erased |
| `CLT3_Kernel_Inductives_BlockInstall` | 28 | 3 | 3 Definition |
| `CLT3_Kernel_Inductives_RecCheck` | 249 | 9 | 1 Datatype, 7 Definition, 1 erased |
| `CLT3_Cached_IndPositivity` | 904 | 39 | 38 Definition, 1 Lean-proved equation |
| `CLT3_Kernel_Inductives_BlockRec` | 14 | 1 | 1 Definition |
| `CLT3_Kernel_Inductives_ClassRead` | 59 | 10 | 3 Datatype, 5 Definition, 2 erased |
| `CLT3_Kernel_Inductives_GenRec` | 112 | 12 | 9 Definition, 3 Datatype |
| `CLT3_Kernel_Inductives_StructParts` | 34 | 5 | 5 Definition |
| `CLT3_Cached_IndRec` | 780 | 33 | 33 Definition |
| `CLT3_Kernel_Inductives_SumInstall` | 27 | 2 | 2 Definition |
| `CLT3_Cached_IndBlock` | 709 | 25 | 25 Definition |
| `CLT3_Cached_IndTail` | 345 | 16 | 16 Definition |
| `CLT3_Kernel_Inductives_BlockTail` | 25 | 2 | 1 Datatype, 1 Definition |
| `CLT3_Kernel_Inductives_StreamRecs` | 32 | 1 | 1 Definition |
| `CLT3_Kernel_Install` | 39 | 3 | 3 Definition |
| `CLT3_Cached_CheckerC` | 306 | 20 | 20 Definition |
| `CLT3_Cached_Needs` | 86 | 8 | 1 erased, 7 Definition |
| `CLT3_Kernel_Inductives_IotaEq` | 106 | 7 | 1 Datatype, 6 Definition |
| `CLT3_Kernel_Inductives_IotaRead` | 106 | 12 | 12 Definition |
| `CLT3_Cached_IotaReadC` | 110 | 7 | 7 Definition |
| `CLT3_Kernel_Basis_And` | 76 | 8 | 8 Definition |
| `CLT3_Kernel_Basis_Empty` | 11 | 1 | 1 Definition |
| `CLT3_Kernel_Basis_Eq` | 11 | 1 | 1 Definition |
| `CLT3_Kernel_Basis_False` | 11 | 1 | 1 Definition |
| `CLT3_Kernel_Basis_Nat` | 11 | 1 | 1 Definition |
| `CLT3_Kernel_Basis_Quot` | 11 | 1 | 1 Definition |
| `CLT3_Kernel_Canon` | 115 | 11 | 11 Definition |
| `CLT3_Kernel_Basis` | 162 | 15 | 15 Definition |
| `CLT3_Kernel_NatOpPinSet` | 37 | 1 | 1 Datatype |
| `CLT3_Kernel_Checker` | 158 | 7 | 7 Definition |
| `CLT3_Kernel_StdAxioms` | 133 | 18 | 18 Definition |
| `CLT3_Kernel_DeclCheck` | 156 | 11 | 11 Definition |
| `CLT3_Cached_ParsedC` | 506 | 18 | 18 Definition |
| `CLT3_Cached_Justify` | 220 | 17 | 1 Datatype, 16 Definition |
| `CLT3_Cached_Decls` | 67 | 3 | 3 Definition |
| `CLT3_IsModel` | 120 | 14 | 2 erased, 12 Definition |
