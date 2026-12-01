# EVAL_REPORT — trusted HOL4 definitions evaluated against Lean

**Result: 0 mismatches.** 50,505 cases over 143 case groups (136 trusted definitions + 7 composite/echo groups); `sh harness/eval/run.sh` exits 0
(`ALL EQUAL`, about 1.5 min; part of `verify.sh` for T1; HOL4 Trindemossen 2). Lean 4.36.0, con-leche `4d39834`. Regenerate Lean's side:
`LEAN=<con-leche checkout> sh harness/eval/regen.sh [--fixtures]`.
Method: Lean `#eval!` prints, for every case, the HOL call (`golden/<fn>.tsv`, inputs shared via `golden/pool.tsv`) and the value as an S-expression
(`(ctor args)`, `(rec fields)`, `[a b]`, `(pair a b)`, `none`/`(some a)`, `T`/`F`); HOL4 parses the call, `EVAL`s it, prints the normal form in the same
grammar (type-directed, `eval.sml`) and compares strings. Files: `harness/eval/README.md`.

## Inputs and provenance
- **Fixtures from the repo's tests**: `tests/e2e/*.ndjson` (lean4export kernel declarations; sources `tests/e2e/src/*.lean`; there is no other test data for blocks:
  `tests/ConLecheTests` never mentions Fragment) translated by `ndjson2fx.py` into Fragment `Decl`s (`Fixtures.lean`; `Fixtures.why` = file::decl and why picked).
  Translated: plain and singly-nested blocks (non-mutual), defs/theorems/axioms with bvar/sort/const/app/lam/pi/let terms of at most 400 nodes. Skipped
  (proj, literals, mdata, mutual, deep nesting, two containers): reported by the script.
  110 fixtures from 85 e2e files: the named blocks Nat (binder_name_proj), List (complete_m3_proj_param), Eq (basis_eq_other_names), And (corner_andpin_std),
  Acc (irrel_commit), Option (nested_idx_param), Or (corner_nest_or_prop), Prod (corner_nestw_u4_bad), PUnit, False, Exists, Tree (direct_fix_tree), HEq, Nat.le;
  plus the smallest block of each of 88 shape classes (params, indices, #ctors, field kinds, nest (p, #args, #idx), large) — 21 are nested, e.g. rose-tree-like
  `nest_rose_prop::RP`, `corner_nestind_d_levels::RR`, `nested_p04::P4C`; **p>0 / args≠[]**: `nested_idx_param::E`, `rec_nested_container_params::T`,
  `nested_idx_param_type::E`; **idx≠[]**: `nested_p07::P7`, `corner_nestind_d_idxred::TI`, `ind_nest_prop::PAnd`; 4 defs, 4 theorems (`defer_axiom_then_value_reject::bad`,
  `cycle_forward::a`, `zero_ctor_false_proof::bogus`, `natop_dep_thm::Nat.add`, …). Each fixture = the block + the declarations it mentions; the environment of
  a spec is its fixture's `applyAll`; scope predicates run against the empty, the pre-spec and the full environment.
- **Hand-made** (branches no test covers; `Main.lean` `hT0..hT5`): ordinary non-member container fields (`Pr (A B) mk (a:A) (b:B) (c:Nat)`), nested position p=1,
  `args=[Nat]`/`[bvar]`, `NestInfo.idx=[Nat.zero]`/`[bvar 0]`, a reflexive field next to a container field in an indexed nested block, a container field with
  `nest = none`, plus 4 hand-written declarations incl. 2 holes. Field-level functions run on every field of every spec and on explicit grids
  (`ihTy` 6 counter tuples x all fields; `fieldNoRecDep` 454 earlier/telescope/index combinations; `classField` bvar 0..4 x k 0..2).
- **Random** (LCG, fixed seeds): 24 levels, 60 expressions (depth 1-4, open terms, constants N/L/c, levels u/v/w), + 15 hand-picked + up to 90 stored types / recursor rules
  of the fixture environments and 60 of their open bodies (`strip`, as in the seed). Name/level lists include duplicates, unequal lengths (`ZIP` truncation), missing
  names, indices past the end (`piDom? q`, `famAt`, `getD`), non-Pi arguments (catch-all clauses).

## Per-function table (group: function #inputs; every row has 0 mismatches)
- *Env, Decl, Modular (`Decl_apply(fold)` = `FOLDL (\E d. Decl_apply d E) Env_empty`, i.e. applyAll)*: ConstInfo_valueQ 5, ConstKind_valueQ 5, Decl_apply 192, Decl_apply(fold) 110, Decl_stores 64, Decl_stores(map) 110, Env_add 20, Env_empty 1, Env_findQ 30, constantsOf 47
- *IndSpec generators / predicates, Field, CtorSpec, Expr_Scoped*: CtorSpec_recFields 14, Expr_Scoped 1440, Field_isRec 40, IndBase_spec 3, IndSpec_FieldBound 660, IndSpec_NestScoped 322, IndSpec_NeverProp 110, IndSpec_Scoped 322, IndSpec_SubsingletonField 1980, IndSpec_classArgs 90, IndSpec_classCtor 42, IndSpec_classField 1710, IndSpec_classFields 60, IndSpec_classTy 90, IndSpec_ctorInfo 161, IndSpec_ctorType 161, IndSpec_ell 110, IndSpec_envCtors 322, IndSpec_envInd 322, IndSpec_extrasN 30, IndSpec_famAt 1320, IndSpec_famVars 440, IndSpec_fieldCtx 440, IndSpec_fieldCtxAt 483, IndSpec_fieldDom 6600, IndSpec_fieldNoRecDep 454, IndSpec_fieldScoped 5152, IndSpec_ihCtx 42, IndSpec_ihCtxAt 42, IndSpec_ihTy 240, IndSpec_ihVal 75, IndSpec_ihValN 1200, IndSpec_indInfo 110, IndSpec_indType 110, IndSpec_indicesAt 440, IndSpec_install 322, IndSpec_installN 60, IndSpec_isK 110, IndSpec_lvls 110, IndSpec_minorTy 483, IndSpec_minorTyK 84, IndSpec_minorTyN 483, IndSpec_minorsCtx 110, IndSpec_minorsCtxK 30, IndSpec_minorsCtxN 110, IndSpec_motiveTy 110, IndSpec_motiveTy1 30, IndSpec_n 110, IndSpec_nI 110, IndSpec_nP 110, IndSpec_oN 30, IndSpec_rec1Ctx 30, IndSpec_rec1Info 30, IndSpec_rec1Type 30, IndSpec_recCtxN 30, IndSpec_recInfo 110, IndSpec_recInfoN 30, IndSpec_recLparams 110, IndSpec_recLvls 110, IndSpec_recType 110, IndSpec_recTypeN 30, IndSpec_rule1BodyTy 42, IndSpec_rule1Rhs 84, IndSpec_rule1Type 42, IndSpec_ruleBodyTy 161, IndSpec_ruleBodyTyN 42, IndSpec_ruleCtx 161, IndSpec_ruleCtxN 42, IndSpec_ruleRhs 483, IndSpec_ruleRhsN 84, IndSpec_ruleType 161, IndSpec_ruleTypeN 42, IndSpec_rules 110, IndSpec_rules1 30, IndSpec_rulesN 30
- *Expr: Syntax, Scope, IsModel readers, Decl helpers*: Expr_args 225, Expr_atCtx 132, Expr_closedAt 900, Expr_consts 225, Expr_hasPis 900, Expr_head 225, Expr_headVarQ 225, Expr_inst 1125, Expr_instChain 1125, Expr_instChainAt 3375, Expr_instL 900, Expr_liftCtx 10, Expr_liftN 900, Expr_lparamsIn 900, Expr_mkAppN 1125, Expr_mkLams 165, Expr_mkPis 165, Expr_motivePos 225, Expr_piConcl 225, Expr_piCount 225, Expr_piDomQ 675, Expr_piDomains 1125, Expr_piResidual 1125, Expr_usesVar 675, Expr_varsAt 16
- *Level, valOf*: Level_eqList 25, Level_eval 96, Level_imaxNat 16, Level_lookupLevel 100, Level_paramsIn 160, Level_subst 640, valOf 100
- *Prelude (against Lean core `Option.getD`, `List.getD`, `List.filterMap`)*: List_filterMap 3, List_getD 6, Option_getD 4
- *NestInfo*: NestInfo_KS 26, NestInfo_Positive 26, NestInfo_isMember 468, NestInfo_memberLevel 26, NestInfo_memberVar 78, NestInfo_nK 26, NestInfo_nPK 26
- *IsModel/EnvModel/Lib on a toy `V = num` (conclV, piBodyV return functions: sampled at 0..5)*: SetLib_lamR 4, SetLib_piProp 2, SetLib_piR 4, SetLib_truthVal 2, SetLib_typeU 3, appList 6, base 3, conclV 40, cons 3, minorsOf 900, piBodyV 120
- *input echo (HOL parses what Lean prints and prints it back)*: echo(Decl-list) 110, echo(Env) 110, echo(Expr) 60, echo(IndSpec) 110, echo(Level) 32

## Not evaluated (20 of the 156 definitions/abbreviations of the statement, plus the types)
- Inductive relations (existence of a derivation; not decidable by evaluation): `Red, DefEq, DefEqLams, DefEqIn, Infer, Checks`; their wrappers `DefOk, ThmOk,
  IndOk, IndSpec_Ok, IndSpec_OkN, Decl_Ok`. (A replay of fixed small derivations on both sides would be the next test; not done.)
- Over the set universe, using Lean's *classical* `decide` (`noncomputable propB/ptB/piV/lamV`, Props over `V`): `SetLib_propB, SetLib_ptB, SetLib_piV, SetLib_lamV,
  SetLib_Strict, SetLib_IsTy`, `interp` (uses `piV/lamV`), `TeleFit, TeleFitV` (Props with `Mem` and `interp`), `RuleHolds, ModelOf, IsModel`.
- No HOL text: `instDecidableEqLevel.decEq` (and `deriving DecidableEq`); the abbreviation `Name`. The classes `SetLib, UnivLib, IndLib, LevelOracle` are conjunctions of
  laws (reading only). Datatypes/structures are exercised only through the echo groups (HOL builds each input with its constructors/records and prints it back).
- Evaluated only on a **toy model**: `base, cons, appList, conclV, piBodyV` (V = num, `SetLib` instance with `sorry` laws, injective-looking operations,
  `app a b = 3a+b+1`, `pt = 7`, ...), `SetLib_truthVal/piProp/piR/lamR/typeU` (the Prop arguments of `sep` are erased in Lean's compiled code, so Lean and HOL agree on
  the wiring of the operations, not on any Prop); `Level_eqList, IndSpec_FieldBound/NeverProp/SubsingletonField` with a toy `LevelOracle`
  (`le` = compare at valuation 0, `eq` = syntactic; laws `sorry`). This is why Lean runs under `#eval!`.

## Harness technicalities (none is a mismatch)
- Lean has no `Decidable` for the Prop-valued predicates. `Expr.Scoped`, `fieldScoped`, `fieldNoRecDep`, `NestScoped`, `Scoped`, `constantsOf`, `FieldBound`,
  `NeverProp`, `SubsingletonField`: `unfold` + instance search (faithful by construction); `∀ i f, l[i]? = some f → P` via one proved generic instance;
  `NestInfo.Positive`: its field clause is copied as `PosField` and `change`d into the goal (Lean checks the definitional equality).
- HOL4: `MEM x l` is `x IN LIST_TO_SET l`; record literals `<| .. |>` are `ARB with ..` update chains (`EVAL (Env_empty)` = `consts_fupd (K []) ARB`, so records are
  compared through their field accessors, as the printer does); `EVAL` needs `ZIP_def`; bounded quantifiers are not decidable by `EVAL`: the harness derives, by kernel
  rewriting of the trusted definition theorems with 5 proved lemmas (`!x. MEM x l ==> P x` <=> `EVERY P l`, `?`, `oEL`/`MAPi`, `?l. o = SOME (Expr_sort l)`, option `!`),
  equations used instead of the definitions in the compset (callees first: a definition compiled earlier keeps its old callee). The trusted theories are unchanged.

## Branch coverage and sensitivity
No coverage tool exists for HOL definitions; `mutate.py` applies ONE semantic mutation to a *copy* of `trusted/` and counts failing cases (mutation: functions failing):
liftN pi-cutoff k+1->k: liftN 262/900; liftN `i<k`->`i<=k`: liftN 154/900; instChainAt offset: 645/3375; Level_subst imax->max: 140/640; imaxNat guard: 6/16;
closedAt pi cutoff: 193/900; Env_add order: Env_add 16/20; memberVar `-1` dropped: 74/75; minorsOf `<`->`<=`: 37/900; classField member `liftN k x 0`->1: 5/1710;
classField non-member `classArgs .. 0`->1: 38/1710; fieldNoRecDep tele index: 94/454; ihVal `n+1`->`n`: 3/75; fieldDom container-without-class branch: 168/6600;
ihTy ordinary-field branch: 126/240; lookupLevel fallback: 77/100; Level_eval succ: 29/96; NestScoped `args+1`: 26/322. All 18 detected.
The `fieldNoRecDep` grid and the per-spec environments (without them `NestScoped` is `T` on every non-nested spec) are there so that these two mutations are
noticed. Not mutation-tested: the three Prelude functions (a Prelude mutation made the copy's rebuild fail in `FragT_Decl`, cause not investigated; they are compared with Lean core directly).
Branches exercised by hand-made inputs: non-member ordinary container fields (hT0/hT1/hT4; classField mutation above), NestInfo p>0/args≠[] (tests + hT1/hT4), reflexive field in nested
block (hT2), catch-alls / out-of-range / unequal zips (random + grids), `fieldDom` at a container field without class (hT3), `ihTy/ihVal` at non-recursive fields: all exercised.
The mutation counts were measured on subsets of the present `golden/` for the mutated functions (on the present one for classField and NestScoped).

## Mismatches
None found: every transcribed definition that can be evaluated agrees with Lean on all 50505 inputs. Remaining risk is outside evaluation: the 20 definitions above, laws
(`SetLib`/`UnivLib`/`IndLib` conjuncts), the 43 rules (`RULES_CHECK`), and Lean `String` (Unicode) vs HOL `string` (all test names are ASCII).
