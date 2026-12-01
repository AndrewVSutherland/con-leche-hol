Theory CL3_Verify_InferIOLeaves_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CL_Verify_Shift_1 CLT_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_Name
  CLT_Verify_Inductives_NestedRead CLT_Kernel_ExprOps CLT3_Kernel_Core CLT_Kernel_CoreDefs CLT3_Kernel_Env
  CLT_Kernel_Basis_Names CL_Verify_InstLevels_1 CLT_Kernel_Level CL_Verify_InferLemmas_1 CL_Verify_EnvWF_1
  CL_Verify_Abstract_1 CLT_Verify_EnvWF CLT_Verify_Shift CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Kernel_TypeChecker_1 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3
  CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7
  CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11
  CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15
  CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19
  CL3_Verify_InferLemmas_20 CL3_Verify_InferIOLemmas_1 CL3_Kernel_CoreIO_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.inferTypeCoreIO_WScoped  Verify_InferIOLeaves.lean:29 *)
Theorem CL_inferTypeCoreIO_WScoped:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d:num) (e:CL_Expr) (t:CL_Expr).
       CL_inferTypeCoreIO mode eager env fuel d e = CL_Except_ok t ==>
       CL_Expr_WScoped d e ==>
       CL_Expr_WScoped d t)
Proof
  rpt gen_tac >> strip_tac >> Induct_on `fuel`
  >- simp [CL_inferTypeCoreIO_zero] >>
  ONCE_REWRITE_TAC [ADD1] >>
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_Expr_WScoped_def] >> rpt strip_tac
  >- fs [CL_inferTypeCoreIO_succ, CL_inferBodyIO_CheckM_def]
  >- (fs [CL_inferTypeCoreIO_succ, CL_inferBodyIO_CheckM_def] >>
      metis_tac [CL_Expr_WScoped_mono, LESS_IMP_LESS_OR_EQ])
  >- gvs [CL_inferTypeCoreIO_succ, CL_inferBodyIO_CheckM_def, CL_Expr_WScoped_def]
  >- (qpat_x_assum `CL_inferTypeCoreIO _ _ _ _ _ (CL_Expr_const _ _) = _` mp_tac >>
      simp [CL_inferTypeCoreIO_succ, CL_inferBodyIO_CheckM_def] >>
      BasicProvers.TOP_CASE_TAC >> simp [CL_Except_bind_simps] >>
      IF_CASES_TAC >> simp [CL_Except_bind_simps] >> strip_tac >>
      gvs [] >>
      irule CL_Expr_WScoped_of_not_hasFvar >>
      simp [CL_Expr_hasFvar_instantiateLevelParams] >>
      fs [CL_EnvWF_def, CL_ConstWF_def] >> metis_tac [CL_Env_findQ_mem])
  >- (drule CL_inferTypeCoreIO_app_inv >> strip_tac >> gvs [] >>
      irule CL_Expr_WScoped_instantiate1_gen >> simp [] >>
      drule CL_whnf_WScoped >> disch_then (drule_then mp_tac) >>
      simp [CL_Expr_WScoped_def] >> metis_tac [])
  >- (drule CL_inferTypeCoreIO_lam_inv >> strip_tac >> gvs [CL_Expr_WScoped_def] >>
      irule CL_WScoped_abstract1 >>
      metis_tac [CL_Expr_WScoped_instantiate1])
  >- (drule CL_inferTypeCoreIO_forall_inv >> simp [CL_Expr_WScoped_def] >>
      strip_tac >> gvs [CL_Expr_WScoped_def])
  >- (drule CL_inferTypeCoreIO_letE_inv >>
      metis_tac [CL_Expr_WScoped_instantiate1_gen])
  >- (qpat_x_assum `CL_inferTypeCoreIO _ _ _ _ _ (CL_Expr_lit _) = _` mp_tac >>
      rename1 `CL_Expr_lit lit` >> Cases_on `lit` >>
      simp [CL_inferTypeCoreIO_succ, CL_inferBodyIO_CheckM_def] >>
      IF_CASES_TAC >> simp [CL_Expr_WScoped_def])
  >- (drule CL_inferTypeCoreIO_proj_inv >> strip_tac >> gvs [] >>
      rename1 `CL_Expr_WScoped d (CL_ProjEntry_typeAt entry us (CL_Expr_getAppArgs te) pe)` >>
      `CL_Expr_WScoped d te` by metis_tac [CL_whnf_WScoped] >>
      drule CL_Expr_WScoped_getAppArgs >> strip_tac >>
      metis_tac [CL_projEntry_typeAt_WScoped])
QED
