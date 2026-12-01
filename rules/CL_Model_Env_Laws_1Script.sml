Theory CL_Model_Env_Laws_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_SetTheory_Core_1 CL_Term_Syntax_1 CL_Kernel_Expr_1
  CL_Kernel_Expr_2 CL_Kernel_PropWhen_1 CL_Semantics_Tower_TowerKit_1 CL_SetTheory_Derive_Empty_1
  CL_SetTheory_Derive_Pair_1 CL_Term_Subst_1 CL_Term_Subst_2 CL_Kernel_ExprOps_1 CL_SetTheory_Derive_Sep_1
  CL_Verify_Denote_VClosed_1 CL_SetTheory_Derive_Universe_1 CL_Verify_InstLevels_1 CL_Verify_InstList_1
  CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Kernel_CoreDefs_1
  CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_Verify_Leaves_1 CL_Verify_Subst_1 CL_Verify_Subst_2
  CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1 CL_Verify_Denote_1
  CL_Verify_Denote_OpenVars_1 CL_Verify_EnvWF_1 CL_Verify_InstSpine_1 CL_SetTheory_Derive_Sigma_1
  CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1
  CL_Verify_InferLemmas_2 CL_SetModel_TupleTower_1 CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Pinned_1
  CL_Verify_ProjTele_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
  CL_Semantics_Interp_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.teleFit_nil_inv  Model_Env_Laws.lean:211 *)
Theorem CL_Model_teleFit_nil_inv:
  !L rho TT rest. CL_SetTheory L ==>
    CL_Model_TeleFit L rho TT [] rest ==> rest = CL_Semantics_interp L rho TT
Proof
  simp [Once CL_Model_TeleFit_cases]
QED

(* Lean: ConLeche.Model.TeleFitPA.take  Model_Env_Laws.lean:391 *)
Theorem CL_Model_TeleFitPA_take:
  !L rho TT rest ass. CL_SetTheory L ==>
    CL_Model_TeleFitPA L rho TT ass rest ==>
    !n. ?mid. CL_Model_TeleFitPA L rho TT (TAKE n ass) mid
Proof
  qsuff_tac `!L rho TT ass rest. CL_Model_TeleFitPA L rho TT ass rest ==>
    !n. ?mid. CL_Model_TeleFitPA L rho TT (TAKE n ass) mid`
  >- metis_tac []
  >> ntac 2 gen_tac >> ho_match_mp_tac CL_Model_TeleFitPA_ind >> conj_tac
  >- (simp [] >> metis_tac [CL_Model_TeleFitPA_nil])
  >> rpt strip_tac >> Cases_on `n`
  >- (simp [] >> metis_tac [CL_Model_TeleFitPA_nil])
  >> fs [] >> first_x_assum (qspec_then `n'` strip_assume_tac)
  >> metis_tac [CL_Model_TeleFitPA_cons]
QED

(* Lean: ConLeche.Model.ctorTypeFamily_eq  Model_Env_Laws.lean:455 *)
Theorem CL_Model_ctorTypeFamily_eq:
  !f (cvj:CL_ConstantVal) TT us.
    CL_Expr_getAppFn (CL_Expr_piResult cvj.type) = CL_Expr_const TT us ==>
    CL_Model_ctorTypeFamily f cvj = CL_ctorFamily f TT
Proof
  simp [CL_Model_ctorTypeFamily_def]
QED

(* Lean: ConLeche.Model.ctorFamily_find  Model_Env_Laws.lean:488 *)
Theorem CL_Model_ctorFamily_find:
  !f (cvj:CL_ConstantVal) cvT caps.
    CL_Model_ctorTypeFamily f cvj = SOME (cvT, caps) ==>
    ?TT us. CL_Expr_getAppFn (CL_Expr_piResult cvj.type) = CL_Expr_const TT us /\
      f TT = SOME (CL_ConstantInfo_indInfo cvT caps)
Proof
  rw [CL_Model_ctorTypeFamily_def, CL_ctorFamily_def] >>
  BasicProvers.EVERY_CASE_TAC >> gvs [] >> metis_tac []
QED
