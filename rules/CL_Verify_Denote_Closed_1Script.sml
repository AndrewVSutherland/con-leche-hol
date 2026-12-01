Theory CL_Verify_Denote_Closed_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_Term_Syntax_1 CL_Kernel_Expr_1 CL_Kernel_Expr_2
  CL_Kernel_PropWhen_1 CL_Term_Subst_1 CL_Term_Subst_2 CL_Kernel_ExprOps_1 CL_Verify_Denote_VClosed_1
  CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Kernel_CoreDefs_1
  CL_Verify_Abstract_1 CL_Verify_Denote_1 CL_Verify_Denote_Depth_1 CL_Verify_Denote_Depth_2
  CL_Verify_Denote_Depth_3 CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.denote_liftN_eq_self  Verify_Denote_Closed.lean:25 *)
Theorem CL_Verify_denote_liftN_eq_self:
  !acval env phi.
    (!n psi. CL_Term_Term_Closed (acval n psi)) ==>
    !e ea.
      ~CL_Expr_hasFvar e ==>
      CL_Expr_looseBVarsBounded 0 e ==>
      CL_Verify_denote acval env phi 0 e = SOME ea ==>
      !n k. CL_Term_Term_liftN n ea k = ea
Proof
  rpt gen_tac >> disch_tac >> rpt strip_tac >>
  ‘CL_Term_Term_Closed ea’ by
    (mp_tac (Q.SPECL [‘acval’, ‘env’, ‘phi’] CL_Verify_denote_closed) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [‘e’, ‘ea’] mp_tac) >>
     simp [CL_Verify_denoteClosed_def]) >>
  irule CL_Term_Term_liftN_eq_self >>
  irule CL_Term_Term_bvarsBelow_mono >> qexists_tac ‘0’ >>
  fs [CL_Term_Term_Closed_def]
QED

(* Lean: ConLeche.Verify.denote_depth_of_closed  Verify_Denote_Closed.lean:38 *)
Theorem CL_Verify_denote_depth_of_closed:
  !env phi acval.
    (!n psi k. CL_Term_Term_liftN 1 (acval n psi) k = acval n psi) ==>
    !e ea.
      ~CL_Expr_hasFvar e ==>
      (!k. CL_Term_Term_liftN 1 ea k = ea) ==>
      CL_Verify_denote acval env phi 0 e = SOME ea ==>
      !d. CL_Verify_denote acval env phi d e = SOME ea
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  Induct_on ‘d’ >> simp [] >>
  ‘CL_Expr_WScoped d e’ by simp [CL_Expr_WScoped_of_not_hasFvar] >>
  ‘CL_Expr_shiftFrom 0 e = e’ by simp [CL_Expr_shiftFrom_eq_self_of_not_hasFvar] >>
  mp_tac (Q.SPECL [‘env’, ‘phi’, ‘acval’] CL_Verify_denote_shiftFrom) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘0’, ‘e’, ‘d’] mp_tac) >>
  simp [ADD1]
QED
