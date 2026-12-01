Theory CL_Semantics_Frame_1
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
  CL_Kernel_CoreDefs_1 CL_Verify_Abstract_1 CL_Verify_Leaves_1 CL_Verify_Subst_1 CL_Verify_Subst_2
  CL_Verify_EnvWF_1 CL_Verify_InstSpine_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2
  CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.frame_open2  Semantics_Frame.lean:19 *)
Theorem CL_Semantics_frame_open2:
  !d ty body.
    CL_Expr_WScoped d ty ==>
    CL_Expr_looseBVarsBounded 0 ty ==>
    CL_Expr_WScoped d body ==>
    CL_Expr_looseBVarsBounded 1 body ==>
    CL_Expr_LeavesBounded ty ==>
    CL_Expr_LeavesBounded body ==>
    CL_Expr_WScoped (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) /\
    CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) /\
    CL_Expr_LeavesBounded (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)
Proof
  rpt gen_tac >> rpt disch_tac >> rpt conj_tac
  >- metis_tac [CL_Expr_WScoped_instantiate1]
  >- (mp_tac (Q.SPECL [`d`, `ty`, `body`, `0`]
                CL_looseBVarsBounded_instantiate1) >> simp [])
  >> fs [CL_Expr_LeavesBounded_def]
  >> rpt strip_tac
  >> drule CL_Expr_fvarLeaves_instantiate1
  >> simp [CL_Expr_fvarLeaves_def]
  >> metis_tac [pairTheory.SND]
QED
