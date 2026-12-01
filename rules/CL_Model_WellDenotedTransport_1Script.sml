Theory CL_Model_WellDenotedTransport_1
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
  CL_Kernel_Expr_2 CL_Kernel_PropWhen_1 CL_SetTheory_Derive_Empty_1 CL_SetTheory_Derive_Pair_1 CL_Term_Subst_1
  CL_Term_Subst_2 CL_Kernel_ExprOps_1 CL_SetTheory_Derive_Sep_1 CL_Verify_Denote_VClosed_1
  CL_SetTheory_Derive_Universe_1 CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_Shift_1 CL_Verify_Shift_2
  CL_Kernel_CoreDefs_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_SetTheory_Derive_Graphs_1
  CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1 CL_Verify_Denote_1 CL_Verify_EnvWF_1
  CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_EnvPreds_1
  CL_SetModel_TupleTower_1 CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Pinned_1 CL_SetModel_Ops_1
  CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1 CL_Semantics_Interp_1 CL_Semantics_Kit_1
  CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1 CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.WellDenoted.letE_val  Model_WellDenotedTransport.lean:26 *)
Theorem CL_Semantics_WellDenoted_letE_val:
  CL_SetTheory L ==>
  CL_Semantics_WellDenoted L rho (CL_Term_Term_letE v b) ==>
  CL_Semantics_WellDenoted L rho v
Proof
  metis_tac [CL_Semantics_WellDenoted_letE]
QED

(* Lean: ConLeche.Model.WellDenotedTy_liftN  Model_WellDenotedTransport.lean:42 *)
Theorem CL_Model_WellDenotedTy_liftN:
  CL_SetTheory L ==> !n e k rho.
    (CL_Model_WellDenotedTy L rho (CL_Term_Term_liftN n e k) <=>
     CL_Model_WellDenotedTy L (CL_Semantics_shiftE n k rho) e)
Proof
  rw [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_liftN,
      CL_Semantics_interp_liftN]
QED

(* Lean: ConLeche.Model.WellDenotedTy_inst0  Model_WellDenotedTransport.lean:48 *)
Theorem CL_Model_WellDenotedTy_inst0:
  CL_SetTheory L ==>
  CL_Semantics_WellDenoted L rho a ==>
  (CL_Model_WellDenotedTy L rho (CL_Term_Term_inst e a 0) <=>
   CL_Model_WellDenotedTy L (CL_Semantics_cons (CL_Semantics_interp L rho a) rho) e)
Proof
  rw [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_inst0,
      CL_Semantics_interp_inst0]
QED

(* Lean: ConLeche.Model.acval_inst_self  Model_WellDenotedTransport.lean:65 *)
Theorem CL_Model_acval_inst_self:
  CL_SetTheory L ==> !env m.
    CL_Model_EnvModel L env m ==> !n psi y k.
      CL_Term_Term_inst (m n psi) y k = m n psi
Proof
  rpt strip_tac >> irule CL_Term_Term_inst_eq_self_of_closed >>
  fs [CL_Model_EnvModel_def]
QED
