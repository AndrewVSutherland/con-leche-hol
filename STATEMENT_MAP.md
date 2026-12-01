# STATEMENT_MAP — the trusted statement of T1 in HOL4, paired with Lean

Lean source: con-leche at 4d39834, `whitepaper/Fragment/*.lean` (Lean 4.36). The 176 trusted declarations are paired with their Lean
originals in the table at the end of this file.

## What to read
1. `trusted/TOP_STATEMENTS.txt` — the theorem to be proved: `∀L lo ds. IndLib L ∧ LevelOracle lo ∧ Checks lo Env_empty ds ⇒ ∃M. IsModel L M (constantsOf ds)`.
2. `trusted/Frag_PreludeScript.sml` and the 14 `trusted/FragT_*Script.sml` (2007 lines; only `Datatype`/`Definition`/`Inductive`/`Type`,
   each under one pointer `(* Lean: name  file:first-last *)`; no proofs, no lemmas, no other comments). Declarations keep the Lean order of their file.
3. This file. Nothing else is trusted. `docs/check/TRUSTED_DEFS_AS_PROVED.txt` shows what the kernel holds for each definition (pattern clauses expanded).

## Encoding decisions (everything that is not a literal transcription)
1. **Classes are hypotheses, not axioms.** `SetLib ⊂ UnivLib ⊂ IndLib` over `V`: ONE record type `'V lib` holds the 16 operations of the three
   classes (Lean order); `SetLib L`, `UnivLib L ⇔ SetLib L ∧ …`, `IndLib L ⇔ UnivLib L ∧ …` are definitions, one conjunct per Lean law in Lean
   order (20 + 12 + 6; the law *names* are not in the HOL text). Implicit binders `{x}` are `∀`. A `SetLib L` therefore leaves the 8 later
   operations unconstrained; under `IndLib L` (the theorem) nothing differs. Record field `univ` is spelt **`univv`** (`L.univ` does not parse in HOL4).
   `LevelOracle`: record `oracle = <| le; eq |>` + predicate `LevelOracle lo` (the two `iff` laws). Definitions take `L` and/or `lo` first exactly when
   the Lean signature has the instance; they use only the operations, never the laws. Lean's explicit `V` argument (`IsModel V M C`) disappears.
2. **Universe levels.** `V : Type u` is the type variable `'V`; HOL has no universe levels and the trusted part has no other universe-polymorphic binder.
3. **`Bool` = `Prop` = `bool`.** `b = true` → `b`, `b = false` → `¬b`, `decide P` → `P`, `&&`/`||` → `∧`/`∨`, `==` → `=` (every `BEq` used is lawful;
   for `String` checked in Lean: `LawfulBEq String`). `propB`/`ptB` (Lean: classical `decide`) are the propositions themselves.
   `deriving DecidableEq`, `instDecidableEqLevel`, `instDecidableEqLevel.decEq` have no HOL text (2 of the 176).
4. **`Name` = `string`.** Lean `String` (Unicode scalars) vs HOL `string` (8-bit chars); only `=` and the literal `""` are used.
5. **Structures** are HOL4 records with the Lean field names; they are built with full literals `<| f := …; … |>` (Lean `⟨…⟩`; defaults `inst := none`,
   `k := false`, `nest := none` written out). `IndSpec extends IndBase` is `<| toIndBase : IndBase; nest : NestInfo option |>`: Lean `S.ctors` reads
   `SS.toIndBase.ctors`. `{ ci with kind := .defn v }` = `ci with kind := ConstKind_defn v`.
6. **Names.** Lean `Fragment.A.b` → `A_b`; `?` → `Q` (`Expr.piDom?` → `Expr_piDomQ`); `ℓ` → `ell`; constructors `Type_ctor` (`Expr.bvar` → `Expr_bvar`);
   rule `Red.iota` → `Red_iota`. Table: `docs/names.tsv`.
7. **Variables** that are HOL4 constants get their last letter doubled: `S`→`SS`, `T`→`TT`, `F`→`FF`, `C`→`CC`, `I`→`II`, `o`→`oo`. Greek and
   subscripts: `Γ`→`Gamma`, `φ`→`phi`, `ρ`→`rho`, `ℓ`→`ell`, `e₁`→`e1`, `S₀`→`S0`. `(· …)` and `fun _ =>` are `\x. …`.
8. **Default arguments.** `Expr.liftN n e (k := 0)`, `Expr.inst e a (k := 0)`: `k` is always written (`e.liftN n` = `Expr_liftN n e 0`).
   Dot notation is unfolded with Lean's argument order (`T.piDom? q` = `Expr_piDomQ TT q`, `A.usesVar i` = `Expr_usesVar i A`); the argument
   order and types of all 151 definitions are machine-compared with Lean's elaborated signatures (`docs/check/TYPES_CHECK.txt`).
9. **Pattern matching.** Clauses are in Lean order with Lean's patterns, catch-alls included; HOL4 resolves overlap first-match, like Lean
   (expansions in `TRUSTED_DEFS_AS_PROVED.txt`). `n + 1` patterns are `SUC n`. A `match` inside a proposition is a `case`.
10. **Lean core functions** → HOL4 library: `xs.zip ys` `ZIP (xs,ys)` (truncating, as Lean); `l.lookup k` `ALOOKUP l k` (first match); `xs[i]?` `oEL i xs`;
    `List.range n` `COUNT_LIST n`; `mapIdx` `MAPi`; `take/drop n` `TAKE/DROP n`; `foldl` `FOLDL`; `filter` `FILTER`; `reverse` `REVERSE`; `all` `EVERY`;
    `x ∈ l`, `contains` `MEM`; `∀ x ∈ l, P` `∀x. MEM x l ⇒ P`; `∃ d ∈ ds, P` `∃d. MEM d ds ∧ P`; `Nodup` `ALL_DISTINCT`; `isSome/isNone/isEmpty`
    `IS_SOME/IS_NONE/NULL`; `Option.map` `OPTION_MAP`; `Max.max` `MAX`; `p.1`/`p.2` `FST`/`SND`; ℕ subtraction truncated in both.
    `Option.getD`, `List.getD`, `List.filterMap` have no exact library constant: `Frag_Prelude` transcribes Lean core's definitions.
11. **Rules** (`FragT_Rules`, translated mechanically from the Lean constructors and compared with them by `harness/check_rules.py`): the five mutually inductive relations are one `Inductive` block; `Red lo env Γ a b`
    etc. take the oracle first (Lean's `[LevelOracle]`), `lo` and `env` are parameters (free in the rules); implicit binders are typed `∀`s;
    Lean's curried premises `P → Q → C` are `P ∧ Q ⇒ C`, same order; `∀ p ∈ xs.zip ys, R p.1 p.2` is `∀p. MEM p (ZIP (xs,ys)) ⇒ R (FST p) (SND p)`.
12. **No memo tables, no fuel** exist in T1: every function is a total structural recursion and is transcribed as such.
13. **Top statement**: instance arguments become the antecedents `IndLib L` and `LevelOracle lo`; `{ds}` and the hypothesis `h` become `∀ds` and an antecedent.

## Checks of the trusted text (outputs in `docs/check/`; `RULES_CHECK` is rerun by `harness/check_rules.py`) and what they do not show
| check | establishes | does not establish |
|---|---|---|
| `POINTERS_CHECK` | each of the 176 has exactly one pointer (174 with text + 2 decidable-equality), no other comment or non-definition in the files | — |
| `TYPES_CHECK` | number, order and types of arguments of all 151 definitions equal Lean's elaborated signatures | bodies |
| `RULES_CHECK` | 43/43 rules: binders and types, premise count and kind, per-premise multisets of variables, numerals, functions/fields | argument *order* inside a premise (that rests on reading) |
| `hol_checks` | no axiom, no oracle tag in the 15 theories; the top statements parse closed at type `bool` | — |
| `quick_eval` | Lean = HOL4 by evaluation on 9 declarations (Nat-, List-, Eq-, Acc-, And-like blocks, a block nested through List, def, thm, hole): the whole final environment, `Decl.stores`, 24 Expr functions at 105 terms (stored types, rule right-hand sides, their open bodies), `Expr.Scoped`, `isK`, `memberLevel`, `recFields` | anything over `V` or the oracle; `Scoped`/`Ok`-style predicates; untaken branches (a full harness is a separate task) |

## Read with extra care (transcribed by hand, not covered by evaluation)
`SetLib_def`/`UnivLib_def`/`IndLib_def` (38 laws), `interp`, `TeleFit`, `TeleFitV`, `piBodyV`, `conclV`, `RuleHolds`, `ModelOf`, `NestInfo_Positive`,
`IndSpec_fieldScoped`, `IndSpec_fieldNoRecDep`, `IndSpec_NestScoped`, `IndSpec_Scoped`, `IndSpec_Ok`, `IndSpec_OkN`, `DefOk`, `ThmOk`, `Decl_Ok`, `Checks`.

## Pairing table

**Frag_Prelude** (25 lines, 3 declarations)

| HOL4 | Lean | source |
|---|---|---|
| `Option_getD` | `Option.getD` | Init/Prelude.lean:3085-3088 |
| `List_getD` | `List.getD` | Init/Data/List/BasicAux.lean:43-44 |
| `List_filterMap` | `List.filterMap` | Init/Data/List/Basic.lean:508-513 |

**FragT_Level** (69 lines, 9 declarations)

| HOL4 | Lean | source |
|---|---|---|
| type `Name` | `Fragment.Name` | Level.lean:24-27 |
| datatype `Level` | `Fragment.Level` | Level.lean:29-43 |
| `Level_imaxNat` | `Fragment.Level.imaxNat` | Level.lean:47-48 |
| `Level_eval` | `Fragment.Level.eval` | Level.lean:50-56 |
| `Level_lookupLevel` | `Fragment.Level.lookupLevel` | Level.lean:82-87 |
| `Level_subst` | `Fragment.Level.subst` | Level.lean:89-95 |
| record `oracle` | `Fragment.LevelOracle` | Level.lean:130-143 |
| `LevelOracle` | `Fragment.LevelOracle` | Level.lean:130-143 |
| `Level_eqList` | `Fragment.Level.eqList` | Level.lean:149-154 |

**FragT_Lib** (112 lines, 13 declarations)

| HOL4 | Lean | source |
|---|---|---|
| record `lib` | `Fragment.SetLib` | Lib.lean:56-125 |
| `SetLib` | `Fragment.SetLib` | Lib.lean:56-125 |
| `SetLib_truthVal` | `Fragment.SetLib.truthVal` | Lib.lean:141-143 |
| `SetLib_piProp` | `Fragment.SetLib.piProp` | Lib.lean:190-196 |
| `SetLib_piR` | `Fragment.SetLib.piR` | Lib.lean:198-201 |
| `SetLib_lamR` | `Fragment.SetLib.lamR` | Lib.lean:203-205 |
| `SetLib_Strict` | `Fragment.SetLib.Strict` | Lib.lean:297-298 |
| `SetLib_IsTy` | `Fragment.SetLib.IsTy` | Lib.lean:300-301 |
| `SetLib_typeU` | `Fragment.SetLib.typeU` | Lib.lean:303-305 |
| `SetLib_propB` | `Fragment.SetLib.propB` | Lib.lean:516-517 |
| `SetLib_ptB` | `Fragment.SetLib.ptB` | Lib.lean:520-521 |
| `SetLib_piV` | `Fragment.SetLib.piV` | Lib.lean:523-524 |
| `SetLib_lamV` | `Fragment.SetLib.lamV` | Lib.lean:526-527 |

**FragT_Univ** (23 lines, 1 declarations)

| HOL4 | Lean | source |
|---|---|---|
| `UnivLib` | `Fragment.UnivLib` | Univ.lean:43-88 |

**FragT_IndLib** (15 lines, 1 declarations)

| HOL4 | Lean | source |
|---|---|---|
| `IndLib` | `Fragment.IndLib` | IndLib.lean:47-68 |

**FragT_Syntax** (91 lines, 10 declarations)

| HOL4 | Lean | source |
|---|---|---|
| datatype `Expr` | `Fragment.Expr` | Syntax.lean:29-48 |
| `Expr_liftN` | `Fragment.Expr.liftN` | Syntax.lean:54-63 |
| `Expr_inst` | `Fragment.Expr.inst` | Syntax.lean:65-75 |
| `Expr_instL` | `Fragment.Expr.instL` | Syntax.lean:112-121 |
| `Expr_mkAppN` | `Fragment.Expr.mkAppN` | Syntax.lean:140-141 |
| `Expr_piDomains` | `Fragment.Expr.piDomains` | Syntax.lean:151-160 |
| `Expr_hasPis` | `Fragment.Expr.hasPis` | Syntax.lean:162-170 |
| `Expr_instChain` | `Fragment.Expr.instChain` | Syntax.lean:198-205 |
| `Expr_instChainAt` | `Fragment.Expr.instChainAt` | Syntax.lean:211-216 |
| `Expr_piResidual` | `Fragment.Expr.piResidual` | Syntax.lean:222-231 |

**FragT_Scope** (59 lines, 5 declarations)

| HOL4 | Lean | source |
|---|---|---|
| `Level_paramsIn` | `Fragment.Level.paramsIn` | Scope.lean:24-30 |
| `Expr_closedAt` | `Fragment.Expr.closedAt` | Scope.lean:36-45 |
| `Expr_consts` | `Fragment.Expr.consts` | Scope.lean:47-55 |
| `Expr_lparamsIn` | `Fragment.Expr.lparamsIn` | Scope.lean:57-66 |
| `Expr_usesVar` | `Fragment.Expr.usesVar` | Scope.lean:68-77 |

**FragT_Spec** (121 lines, 14 declarations)

| HOL4 | Lean | source |
|---|---|---|
| datatype `Field` | `Fragment.Field` | Spec.lean:28-50 |
| `Field_isRec` | `Fragment.Field.isRec` | Spec.lean:54-59 |
| record `CtorSpec` | `Fragment.CtorSpec` | Spec.lean:68-78 |
| record `IndBase` | `Fragment.IndBase` | Spec.lean:80-103 |
| record `NestInfo` | `Fragment.NestInfo` | Spec.lean:105-136 |
| record `IndSpec` | `Fragment.IndSpec` | Spec.lean:138-143 |
| `IndBase_spec` | `Fragment.IndBase.spec` | Spec.lean:145-147 |
| `NestInfo_nPK` | `Fragment.NestInfo.nPK` | Spec.lean:161-162 |
| `NestInfo_KS` | `Fragment.NestInfo.KS` | Spec.lean:164-165 |
| `NestInfo_nK` | `Fragment.NestInfo.nK` | Spec.lean:167-168 |
| `NestInfo_memberVar` | `Fragment.NestInfo.memberVar` | Spec.lean:170-173 |
| `NestInfo_isMember` | `Fragment.NestInfo.isMember` | Spec.lean:175-180 |
| `NestInfo_Positive` | `Fragment.NestInfo.Positive` | Spec.lean:182-208 |
| `NestInfo_memberLevel` | `Fragment.NestInfo.memberLevel` | Spec.lean:210-215 |

**FragT_Env** (66 lines, 9 declarations)

| HOL4 | Lean | source |
|---|---|---|
| record `RecRule` | `Fragment.RecRule` | Env.lean:32-63 |
| datatype `ConstKind` | `Fragment.ConstKind` | Env.lean:65-86 |
| `ConstKind_valueQ` | `Fragment.ConstKind.value?` | Env.lean:90-93 |
| record `ConstInfo` | `Fragment.ConstInfo` | Env.lean:97-106 |
| `ConstInfo_valueQ` | `Fragment.ConstInfo.value?` | Env.lean:110-111 |
| record `Env` | `Fragment.Env` | Env.lean:115-120 |
| `Env_findQ` | `Fragment.Env.find?` | Env.lean:124-125 |
| `Env_empty` | `Fragment.Env.empty` | Env.lean:127-128 |
| `Env_add` | `Fragment.Env.add` | Env.lean:130-131 |

**FragT_Rules** (512 lines, 1 declarations)

| HOL4 | Lean | source |
|---|---|---|
| relation(s) `Red`, `DefEq`, `DefEqLams`, `DefEqIn`, `Infer` | `Fragment.Red`<br>`Fragment.DefEq`<br>`Fragment.DefEqLams`<br>`Fragment.DefEqIn`<br>`Fragment.Infer` | Rules.lean:58-527<br>Rules.lean:529-668<br>Rules.lean:670-714<br>Rules.lean:716-737<br>Rules.lean:739-796 |

**FragT_Interp** (22 lines, 2 declarations)

| HOL4 | Lean | source |
|---|---|---|
| `cons` | `Fragment.cons` | Interp.lean:69-72 |
| `interp` | `Fragment.interp` | Interp.lean:138-146 |

**FragT_EnvModel** (32 lines, 4 declarations)

| HOL4 | Lean | source |
|---|---|---|
| `TeleFit` | `Fragment.TeleFit` | EnvModel.lean:62-70 |
| `appList` | `Fragment.appList` | EnvModel.lean:72-73 |
| `TeleFitV` | `Fragment.TeleFitV` | EnvModel.lean:82-89 |
| `piBodyV` | `Fragment.piBodyV` | EnvModel.lean:100-106 |

**FragT_IsModel** (107 lines, 14 declarations)

| HOL4 | Lean | source |
|---|---|---|
| `base` | `Fragment.base` | IsModel.lean:61-63 |
| `valOf` | `Fragment.valOf` | IsModel.lean:65-68 |
| `Expr_piDomQ` | `Fragment.Expr.piDom?` | IsModel.lean:74-79 |
| `Expr_piCount` | `Fragment.Expr.piCount` | IsModel.lean:81-84 |
| `Expr_piConcl` | `Fragment.Expr.piConcl` | IsModel.lean:86-89 |
| `Expr_head` | `Fragment.Expr.head` | IsModel.lean:91-94 |
| `Expr_args` | `Fragment.Expr.args` | IsModel.lean:96-99 |
| `Expr_headVarQ` | `Fragment.Expr.headVar?` | IsModel.lean:101-105 |
| `Expr_motivePos` | `Fragment.Expr.motivePos` | IsModel.lean:107-110 |
| `minorsOf` | `Fragment.minorsOf` | IsModel.lean:114-124 |
| `conclV` | `Fragment.conclV` | IsModel.lean:126-133 |
| `RuleHolds` | `Fragment.RuleHolds` | IsModel.lean:137-164 |
| `ModelOf` | `Fragment.ModelOf` | IsModel.lean:166-183 |
| `IsModel` | `Fragment.IsModel` | IsModel.lean:186-190 |

**FragT_Decl** (716 lines, 83 declarations)

| HOL4 | Lean | source |
|---|---|---|
| `Expr_mkPis` | `Fragment.Expr.mkPis` | Decl.lean:70-73 |
| `Expr_mkLams` | `Fragment.Expr.mkLams` | Decl.lean:75-78 |
| `Expr_varsAt` | `Fragment.Expr.varsAt` | Decl.lean:99-101 |
| `Expr_liftCtx` | `Fragment.Expr.liftCtx` | Decl.lean:103-108 |
| `Expr_atCtx` | `Fragment.Expr.atCtx` | Decl.lean:118-127 |
| `IndSpec_nP` | `Fragment.IndSpec.nP` | Decl.lean:137-138 |
| `IndSpec_nI` | `Fragment.IndSpec.nI` | Decl.lean:139-140 |
| `IndSpec_n` | `Fragment.IndSpec.n` | Decl.lean:141-142 |
| `IndSpec_lvls` | `Fragment.IndSpec.lvls` | Decl.lean:143-144 |
| `IndSpec_ell` | `Fragment.IndSpec.ℓ` | Decl.lean:145-146 |
| `IndSpec_recLparams` | `Fragment.IndSpec.recLparams` | Decl.lean:150-152 |
| `IndSpec_recLvls` | `Fragment.IndSpec.recLvls` | Decl.lean:153-154 |
| `IndSpec_famAt` | `Fragment.IndSpec.famAt` | Decl.lean:156-159 |
| `IndSpec_famVars` | `Fragment.IndSpec.famVars` | Decl.lean:161-163 |
| `IndSpec_classArgs` | `Fragment.IndSpec.classArgs` | Decl.lean:167-172 |
| `IndSpec_classTy` | `Fragment.IndSpec.classTy` | Decl.lean:174-177 |
| `IndSpec_fieldDom` | `Fragment.IndSpec.fieldDom` | Decl.lean:179-187 |
| `IndSpec_fieldCtx` | `Fragment.IndSpec.fieldCtx` | Decl.lean:189-193 |
| `IndSpec_fieldCtxAt` | `Fragment.IndSpec.fieldCtxAt` | Decl.lean:199-202 |
| `IndSpec_indicesAt` | `Fragment.IndSpec.indicesAt` | Decl.lean:204-206 |
| `IndSpec_indType` | `Fragment.IndSpec.indType` | Decl.lean:210-212 |
| `IndSpec_ctorType` | `Fragment.IndSpec.ctorType` | Decl.lean:214-217 |
| `IndSpec_motiveTy` | `Fragment.IndSpec.motiveTy` | Decl.lean:219-221 |
| `CtorSpec_recFields` | `Fragment.CtorSpec.recFields` | Decl.lean:223-230 |
| `IndSpec_ihTy` | `Fragment.IndSpec.ihTy` | Decl.lean:232-244 |
| `IndSpec_ihCtxAt` | `Fragment.IndSpec.ihCtxAt` | Decl.lean:246-250 |
| `IndSpec_ihCtx` | `Fragment.IndSpec.ihCtx` | Decl.lean:252-255 |
| `IndSpec_minorTy` | `Fragment.IndSpec.minorTy` | Decl.lean:257-266 |
| `IndSpec_minorsCtx` | `Fragment.IndSpec.minorsCtx` | Decl.lean:268-271 |
| `IndSpec_recType` | `Fragment.IndSpec.recType` | Decl.lean:273-278 |
| `IndSpec_ihVal` | `Fragment.IndSpec.ihVal` | Decl.lean:280-293 |
| `IndSpec_ruleCtx` | `Fragment.IndSpec.ruleCtx` | Decl.lean:295-298 |
| `IndSpec_ruleBodyTy` | `Fragment.IndSpec.ruleBodyTy` | Decl.lean:300-306 |
| `IndSpec_ruleType` | `Fragment.IndSpec.ruleType` | Decl.lean:308-313 |
| `IndSpec_ruleRhs` | `Fragment.IndSpec.ruleRhs` | Decl.lean:315-322 |
| `IndSpec_isK` | `Fragment.IndSpec.isK` | Decl.lean:324-332 |
| `IndSpec_rules` | `Fragment.IndSpec.rules` | Decl.lean:334-339 |
| `IndSpec_classField` | `Fragment.IndSpec.classField` | Decl.lean:356-363 |
| `IndSpec_classFields` | `Fragment.IndSpec.classFields` | Decl.lean:365-368 |
| `IndSpec_classCtor` | `Fragment.IndSpec.classCtor` | Decl.lean:388-390 |
| `IndSpec_oN` | `Fragment.IndSpec.oN` | Decl.lean:392-394 |
| `IndSpec_motiveTy1` | `Fragment.IndSpec.motiveTy1` | Decl.lean:396-398 |
| `IndSpec_minorTyN` | `Fragment.IndSpec.minorTyN` | Decl.lean:400-409 |
| `IndSpec_minorTyK` | `Fragment.IndSpec.minorTyK` | Decl.lean:411-423 |
| `IndSpec_minorsCtxN` | `Fragment.IndSpec.minorsCtxN` | Decl.lean:425-428 |
| `IndSpec_minorsCtxK` | `Fragment.IndSpec.minorsCtxK` | Decl.lean:430-432 |
| `IndSpec_extrasN` | `Fragment.IndSpec.extrasN` | Decl.lean:434-438 |
| `IndSpec_recCtxN` | `Fragment.IndSpec.recCtxN` | Decl.lean:440-443 |
| `IndSpec_recTypeN` | `Fragment.IndSpec.recTypeN` | Decl.lean:445-448 |
| `IndSpec_rec1Ctx` | `Fragment.IndSpec.rec1Ctx` | Decl.lean:450-452 |
| `IndSpec_rec1Type` | `Fragment.IndSpec.rec1Type` | Decl.lean:454-457 |
| `IndSpec_ihValN` | `Fragment.IndSpec.ihValN` | Decl.lean:459-473 |
| `IndSpec_ruleCtxN` | `Fragment.IndSpec.ruleCtxN` | Decl.lean:475-479 |
| `IndSpec_ruleBodyTyN` | `Fragment.IndSpec.ruleBodyTyN` | Decl.lean:481-486 |
| `IndSpec_ruleTypeN` | `Fragment.IndSpec.ruleTypeN` | Decl.lean:488-489 |
| `IndSpec_rule1BodyTy` | `Fragment.IndSpec.rule1BodyTy` | Decl.lean:491-495 |
| `IndSpec_rule1Type` | `Fragment.IndSpec.rule1Type` | Decl.lean:497-499 |
| `IndSpec_ruleRhsN` | `Fragment.IndSpec.ruleRhsN` | Decl.lean:501-507 |
| `IndSpec_rule1Rhs` | `Fragment.IndSpec.rule1Rhs` | Decl.lean:509-516 |
| `IndSpec_rulesN` | `Fragment.IndSpec.rulesN` | Decl.lean:518-522 |
| `IndSpec_rules1` | `Fragment.IndSpec.rules1` | Decl.lean:524-530 |
| `IndSpec_indInfo` | `Fragment.IndSpec.indInfo` | Decl.lean:534-535 |
| `IndSpec_ctorInfo` | `Fragment.IndSpec.ctorInfo` | Decl.lean:537-539 |
| `IndSpec_recInfo` | `Fragment.IndSpec.recInfo` | Decl.lean:541-543 |
| `IndSpec_envInd` | `Fragment.IndSpec.envInd` | Decl.lean:545-546 |
| `IndSpec_envCtors` | `Fragment.IndSpec.envCtors` | Decl.lean:548-551 |
| `IndSpec_recInfoN` | `Fragment.IndSpec.recInfoN` | Decl.lean:553-556 |
| `IndSpec_rec1Info` | `Fragment.IndSpec.rec1Info` | Decl.lean:558-560 |
| `IndSpec_installN` | `Fragment.IndSpec.installN` | Decl.lean:562-565 |
| `IndSpec_install` | `Fragment.IndSpec.install` | Decl.lean:567-572 |
| `Expr_Scoped` | `Fragment.Expr.Scoped` | Decl.lean:580-584 |
| `DefOk` | `Fragment.DefOk` | Decl.lean:592-606 |
| `ThmOk` | `Fragment.ThmOk` | Decl.lean:608-618 |
| `IndSpec_fieldScoped` | `Fragment.IndSpec.fieldScoped` | Decl.lean:641-656 |
| `IndSpec_fieldNoRecDep` | `Fragment.IndSpec.fieldNoRecDep` | Decl.lean:658-669 |
| `IndSpec_NestScoped` | `Fragment.IndSpec.NestScoped` | Decl.lean:671-692 |
| `IndSpec_Scoped` | `Fragment.IndSpec.Scoped` | Decl.lean:694-710 |
| `IndSpec_FieldBound` | `Fragment.IndSpec.FieldBound` | Decl.lean:712-717 |
| `IndSpec_NeverProp` | `Fragment.IndSpec.NeverProp` | Decl.lean:719-721 |
| `IndSpec_SubsingletonField` | `Fragment.IndSpec.SubsingletonField` | Decl.lean:723-730 |
| `IndSpec_Ok` | `Fragment.IndSpec.Ok` | Decl.lean:732-777 |
| `IndSpec_OkN` | `Fragment.IndSpec.OkN` | Decl.lean:779-823 |
| `IndOk` | `Fragment.IndOk` | Decl.lean:827-832 |

**FragT_Modular** (52 lines, 6 declarations)

| HOL4 | Lean | source |
|---|---|---|
| datatype `Decl` | `Fragment.Decl` | Modular.lean:147-157 |
| `Decl_apply` | `Fragment.Decl.apply` | Modular.lean:161-166 |
| `Decl_Ok` | `Fragment.Decl.Ok` | Modular.lean:168-176 |
| `Decl_stores` | `Fragment.Decl.stores` | Modular.lean:185-186 |
| `constantsOf` | `Fragment.constantsOf` | Modular.lean:215-220 |
| relation(s) `Checks` | `Fragment.Checks` | Modular.lean:222-226 |
