# STATEMENT_MAP_T4 — consistency: `False` is empty in every model, and no accepted stream has a constant of type `False`

T3 proves that a stream the checker accepts has a model. T4 adds what Lean derives from it: in such a model the prelude's `False`
denotes the empty set and `Eq` denotes equality, and therefore **no accepted stream contains a constant (axiom, definition, theorem)
whose type is `False`**. Lean: `ConLeche/Semantics/IsModelBasis.lean`, `ConLeche/Semantics/NoFalse.lean`, the definitions
`ConLeche/IsModel.lean:226-275` (commit 4d39834). HOL4: `trusted_t4/` on top of the unchanged `trusted_t2/` and `trusted_t3/`;
proofs in `consistency/` (9 theories). Everything in STATEMENT_MAP_T2.md and STATEMENT_MAP_T3.md still holds.

## Trusted text: 9 definitions, generated

`trusted_t4/CLT4_IsModelBasisScript.sml` is exactly what `harness/t3/gen3.py` appends to `CLT3_IsModel` when the five Lean theorems
below are added to the roots of the export (`harness/t4/roots.txt`); nothing else of `trusted_t3/` changes
(`sh harness/regen_check.sh <Lean checkout>` reruns this and compares; `harness/t4/t4_from_gen.py`).

| Lean (`ConLeche/IsModel.lean`) | HOL | reads as |
|---|---|---|
| `ConstantInfo.type` :226 | `CL_ConstantInfo_type c` | the type of a constant |
| `HasConstant C n ps T` :233 | `CL_HasConstant CC n ps TT` | `C` has a constant named `n` with level parameters `ps` and type `T` |
| `falseRecType u` :237 | `CL_falseRecType u` | `(motive : False → Sort u) → (t : False) → motive t`, as a term |
| `DeclaresFalse C` :266 | `CL_DeclaresFalse CC` | `C` has `False.rec` at that type, at some level-parameter name |
| `eqType`, `eqApp`, `eqReflType`, `eqRecType` :242-264 | `CL_eqType`, `CL_eqApp`, `CL_eqReflType`, `CL_eqRecType` | the types of `Eq`, `Eq.refl`, `Eq.rec`, as terms |
| `DeclaresEq C` :270 | `CL_DeclaresEq CC` | `C` has `Eq`, `Eq.refl`, `Eq.rec` at those types |

`DeclaresFalse` asks only for the recursor: nothing in `IsModel` treats the name `False` specially; what makes `⟦False⟧` empty is the
membership of `False.rec` in what its type denotes.

## The statements (`trusted_t4/TOP_STATEMENTS.txt`)

Five are generated from the elaborated Lean statements; two are compositions, written by hand and marked as such in the file.

| HOL theorem (`CL4_Top`) | Lean | says |
|---|---|---|
| `CL_IsModel_false_empty` | `IsModel.false_empty`, IsModelBasis.lean:43 | in a model of constants that declare `False`: `model False [] = ∅` |
| `CL_IsModel_eq_eqv` | `IsModel.eq_eqv`, IsModelBasis.lean:60 | in a model of constants that declare `Eq`: `@Eq.{k} A a b` denotes `eqv a b` (the truth value of `a = b`) for `A ∈ univ k`, `a, b ∈ A` |
| `CL_IsModel_no_false_record` | `IsModel.no_false_record`, IsModelBasis.lean:134 | a model of constants that declare `False` has no constant of type `False`, at any level parameters |
| `CL_IsModel_no_False_constant` | `IsModel.no_False_constant`, NoFalse.lean:31 | the same, from the existence of a model |
| `CL_checkDecls_declaresFalse_of_constant` | `checkDecls_declaresFalse_of_constant`, NoFalse.lean:38 | **model-free**: an accepted stream that has a constant of type `False` declares the prelude's `False` (the name `False` in an accepted environment is the pinned block) |
| `CL_no_False_of_declaresFalse` | composition: `model_exists` + `IsModel.no_False_constant` | no accepted stream that declares `False` has a constant of type `False` |
| `CL_no_False` | composition of the two rows above; the last step of Lean's `json_no_False` (Model/IsModelJson.lean:55-62) | **no accepted stream has a constant of type `False`** |

```
CL_no_False:
!L. CL_SetTheory L ==>
    (!pins maxNatSize ds.
       CL_Except_isOk (CL_Cached_checkDecls CL_CheckMode_verified pins maxNatSize ds) ==>
       (!c. MEM c (CL_constantsOf ds) ==> CL_ConstantInfo_type c = CL_Expr_const CL_falseName [] ==> F))
```

How to read it. `ds` is the stream of declarations the checker was given; `CL_constantsOf ds` are its constants (T3's
`CL_Declaration_constants`: a definition whose value uses `sorryAx` counts as an axiom of its statement, `sorryAx` itself as nothing);
"type `False`" means the type is literally the constant `False` (`.const falseName []`). Lean states the same for one run of the
binary (`main_no_False`, ConLeche/MainTheorem.lean:55, through the parser and the driver, which are not ported).

**The set theory is a hypothesis.** `CL_SetTheory L` (ZF⁻ with an ω-chain of Grothendieck universes over a type `'a`) appears on the
left although the conclusion does not mention `L`: the statement is "if such a set theory exists, then …", exactly as in Lean
(`(V : Type w) [SetTheory V]`). HOL cannot prove that one exists.

## Proof scripts (`consistency/`, untrusted)

| theory | content |
|---|---|
| `CL4_IsModelBasis_1` | `IsModel.mem_of_hasRecord`, `false_empty`, `eq_eqv`, `no_false_record` (port of IsModelBasis.lean) |
| `CL4_NoFalse_1` | `no_False_constant`; `CL_no_False_of_declaresFalse` from `CL_model_exists` |
| `CL4_Verify_IsModelRecords_4` | port of `Verify/IsModelRecords.lean:615-828`: `checkDeclStepC_basisNamesOk`, `declsRun_basisNamesOk`, `mem_sideRecords_ind`, `checkDecls_pinned`, `pinCopyOk_cv`, `checkDecls_declaresFalse` (Lean's `decide`/`rfl` steps are `EVAL_TAC` lemmas) |
| `CL4_Verify_Cached_DeclPushes_6` | `checkRecordC_yields`, `checkDecls_env` (`Verify/Cached/DeclPushes.lean:743, 784`) |
| `CL4_Verify_Cached_JustifyBridge_1` | `checkRecordC_justified_run` (`Verify/Cached/JustifyBridge.lean:29`) |
| `CL4_Kernel_CheckDecl_2`, `CL4_Semantics_DeclWF_2` | the definition `checkDeclsPure` (`Kernel/CheckDecl.lean:184`, untrusted, used in one statement) and the port of `Semantics/DeclWF.lean:296-362` (`checkDecl_envWF` … `checkDecls_envWF`) |
| `CL4_NoFalse_2` | `checkDecls_declaresFalse_of_constant` |
| `CL4_Top` | the seven statements, verbatim; `CL_no_False` by composition |

`verify.sh --tier T4` also compares `CL_no_False` and `CL_no_False_of_declaresFalse` with terms built constant by constant
(`harness/expect/T4.sml`), independently of any parser.
