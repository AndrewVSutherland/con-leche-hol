Theory CL3_Model_Denotes_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CL_Semantics_Interp_1 CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax
  CLT_Verify_Denote CL_Verify_Denote_1 CL_Verify_Denote_Lemmas_1 CLT3_IsModel CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CLT_Kernel_ExprOps CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs
  CLT_Kernel_CoreDefs CLT_Kernel_Level CL_Semantics_BasisOk_1 CLT_Verify_Denote_VClosed CLT_SetModel_Ops
  CLT_SetTheory_Core CLT_Verify_Shift CLT_Verify_Level CL_Verify_Abstract_1 CL_Verify_Shift_1
  CL3_Verify_Close_1 CL3_Denotes_1 CL3_Model_Denotes_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun at_zero th = SIMP_RULE (srw_ss ()) []
  (SPEC ``0:num`` (SPECL [``d:num``, ``ty:CL_Expr``, ``e:CL_Expr``] th));

fun binder_tac inv rule =
  rpt strip_tac >> drule inv >> strip_tac >>
  gvs [CL_Semantics_interp_def, at_zero CL_Expr_closeN_instantiate1,
       at_zero CL_Expr_fvarsBelow_instantiate1,
       at_zero CL_looseBVarsBounded_instantiate1] >>
  irule rule >> simp [CL_Model_push_eq_cons] >> metis_tac [];

(* Lean: ConLeche.Model.Denotes_of_denote  Model_Denotes.lean:191 *)
Theorem CL_Model_Denotes_of_denote:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       (!(n:CL_Name) (psi:CL_Name -> num). CL_Term_Term_Closed (acval n psi)) ==>
       (!(env:CL_Env) (phi:CL_Name -> num) (d:num) (e:CL_Expr) (ta:CL_Term_Term).
          CL_Verify_denote acval env phi d e = SOME ta ==>
          CL_Expr_fvarsBelow d e ==>
          CL_Expr_looseBVarsBounded 0 e ==>
          (!(rho:num -> 'V).
             CL_Denotes L (CL_Model_cvalOf L acval) env phi rho (CL_Expr_closeN d e 0)
               (CL_Semantics_interp L rho ta))))
Proof
  gen_tac >> disch_tac >>
  `!acval env phi d e.
       (!n psi. CL_Term_Term_Closed (acval n psi)) ==>
       !ta. CL_Verify_denote acval env phi d e = SOME ta ==>
         CL_Expr_fvarsBelow d e ==> CL_Expr_looseBVarsBounded 0 e ==>
         !rho. CL_Denotes L (CL_Model_cvalOf L acval) env phi rho
                  (CL_Expr_closeN d e 0) (CL_Semantics_interp L rho ta)`
    suffices_by (DISCH_THEN (fn th => metis_tac [th])) >>
  ho_match_mp_tac CL_Verify_denote_ind >>
  (rpt conj_tac >| map (fn tac =>
    simp [CL_Expr_closeN_def, CL_Expr_fvarsBelow_def,
          CL_Expr_looseBVarsBounded_def] >> tac)
    [simp [CL_Verify_denote_def, CL_Semantics_interp_def, CL_Denotes_sort],
      simp [CL_Verify_denote_def, CL_Semantics_interp_def, CL_Denotes_bvar],
      (rpt strip_tac >> gvs [CL_Verify_denote_def, AllCaseEqs()] >>
       simp [CL_Model_interp_cvalOf] >> irule CL_Denotes_const >> metis_tac []),
      binder_tac CL_Verify_denote_forallE_inv CL_Denotes_pi,
      binder_tac CL_Verify_denote_lam_inv CL_Denotes_lam,
      (rpt strip_tac >> drule CL_Verify_denote_app_inv >> strip_tac >>
       gvs [CL_Semantics_interp_def] >> irule CL_Denotes_app >> metis_tac []),
      binder_tac CL_Verify_denote_letE_inv CL_Denotes_letE,
      (rpt strip_tac >> drule CL_Verify_denote_proj_inv >> strip_tac >>
       gvs [CL_Semantics_projNV_interp, GSYM CL_Model_field_eq_projS] >>
       irule CL_Denotes_proj_table >> metis_tac []),
      (Cases_on `CL_natLitSupported env` >> simp [CL_Verify_denote_def] >>
       rpt strip_tac >> gvs [] >> irule CL_Denotes_natLit >>
       irule CL_Model_Denotes_natLitToConstructor >> simp []),
      (Cases_on `CL_strLitSupported env` >> simp [CL_Verify_denote_def] >>
       rpt strip_tac >> gvs [] >> irule CL_Denotes_strLit >>
       irule CL_Model_Denotes_strLitToConstructor >> simp []),
      simp [CL_Verify_denote_def]])
QED
