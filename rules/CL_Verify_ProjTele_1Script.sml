Theory CL_Verify_ProjTele_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Kernel_Basis CLT_Kernel_Basis_And CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Empty CLT_Kernel_Basis_Eq
  CLT_Kernel_Basis_False CLT_Kernel_Basis_Names CLT_Kernel_Basis_Nat CLT_Kernel_Basis_Quot CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq CLT_Kernel_Level
  CLT_Kernel_MixHash CLT_Kernel_Name CLT_Kernel_NatHash CLT_Kernel_PropRead CLT_Kernel_PropWhen
  CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Model_Rules_IORel CLT_Model_Rules_Inputs
  CLT_Model_Rules_Motive CLT_Prelude CLT_Rules_Rel CLT_Semantics_Interp CLT_Semantics_Sat
  CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_SetModel_Ops CLT_SetModel_Tower
  CLT_SetModel_TupleTower CLT_SetModel_Value CLT_SetTheory_Basic CLT_SetTheory_Core CLT_SetTheory_Derive_Choice
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Natrec CLT_SetTheory_Derive_Omega
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Quot CLT_SetTheory_Derive_Sep
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Tg CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Univ
  CLT_Term_Const CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote_OpenVars CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvPreds
  CLT_Verify_EnvWF CLT_Verify_Inductives_NestedRead CLT_Verify_InferLeaves CLT_Verify_Level CLT_Verify_ProjTele
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_Kernel_Expr_1 CL_Kernel_Expr_2 CL_Kernel_PropWhen_1
  CL_Kernel_ExprOps_1 CL_Verify_InstLevels_1 CL_Verify_InstList_1 CL_Verify_Shift_1 CL_Verify_Shift_2
  CL_Kernel_CoreDefs_1 CL_Verify_Leaves_1 CL_Verify_Subst_1 CL_Verify_Subst_2 CL_Verify_EnvWF_1
  CL_Verify_InstSpine_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.projTele_instantiate1  Verify_ProjTele.lean:38 *)
Theorem CL_projTele_instantiate1:
  !k body a c. CL_Expr_instantiate1 (CL_projTele k body) a c =
    CL_projTele k (CL_Expr_instantiate1 body a (c + k))
Proof
  Induct_on `k` >>
  simp [CL_projTele_def, CL_Expr_instantiate1_def, GSYM ADD1,
        AC ADD_ASSOC ADD_COMM]
QED

(* Lean: ConLeche.instPisAt_projTele  Verify_ProjTele.lean:47 *)
Theorem CL_instPisAt_projTele:
  !args body. CL_Expr_instPisAt args (CL_projTele (LENGTH args) body) =
    SOME (REPLICATE (LENGTH args) (CL_Expr_sort CL_Level_zero),
          CL_Expr_instSpine args (LENGTH args - 1) body)
Proof
  Induct_on `args` >>
  simp [CL_projTele_def, CL_Expr_instPisAt_def, CL_Expr_instSpine_def,
        CL_projTele_instantiate1, REPLICATE]
QED

(* Lean: ConLeche.projTele_hasFvar  Verify_ProjTele.lean:62 *)
Theorem CL_projTele_hasFvar:
  !k body. CL_Expr_hasFvar (CL_projTele k body) = CL_Expr_hasFvar body
Proof
  Induct_on `k` >> simp [CL_projTele_def, CL_Expr_hasFvar_def]
QED

(* Lean: ConLeche.projTele_looseBVarsBounded  Verify_ProjTele.lean:67 *)
Theorem CL_projTele_looseBVarsBounded:
  !k body c. CL_Expr_looseBVarsBounded c (CL_projTele k body) =
    CL_Expr_looseBVarsBounded (c + k) body
Proof
  Induct_on `k` >>
  simp [CL_projTele_def, CL_Expr_looseBVarsBounded_def, GSYM ADD1,
        AC ADD_ASSOC ADD_COMM]
QED

(* Lean: ConLeche.projTele_stripPis  Verify_ProjTele.lean:92 *)
Theorem CL_projTele_stripPis:
  !k body. CL_Expr_stripPis k (CL_projTele k body) =
    SOME (REPLICATE k (CL_Expr_sort CL_Level_zero), body)
Proof
  Induct_on `k` >> simp [CL_projTele_def, CL_Expr_stripPis_def, REPLICATE]
QED

(* Lean: ConLeche.instPisAt_typeAt  Verify_ProjTele.lean:99 *)
Theorem CL_instPisAt_typeAt:
  !(entry:CL_ProjEntry) us targs. LENGTH targs = entry.numParams ==>
    !pe. CL_Expr_instPisAt (targs ++ [pe])
       (CL_projTele (entry.numParams + 1)
         (CL_Expr_instantiateLevelParams entry.levelParams us entry.body)) =
      SOME (REPLICATE (entry.numParams + 1) (CL_Expr_sort CL_Level_zero),
            CL_ProjEntry_typeAt entry us targs pe)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  qspecl_then [`targs ++ [pe]`,
    `CL_Expr_instantiateLevelParams entry.levelParams us entry.body`]
    mp_tac CL_instPisAt_projTele >>
  simp [CL_ProjEntry_typeAt_eq_instSpine]
QED
