Theory CL3_Verify_InferLeaves_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CL_Verify_Shift_1 CLT_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_Name
  CLT_Verify_Inductives_NestedRead CLT_Kernel_ExprOps CLT3_Kernel_Core CLT_Kernel_CoreDefs CLT3_Kernel_Env
  CLT_Kernel_Basis_Names CL_Verify_InstLevels_1 CLT_Kernel_Level CL_Verify_InferLemmas_1 CL_Verify_EnvWF_1
  CL_Verify_Abstract_1 CLT_Verify_EnvWF CLT_Verify_Shift CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18
  CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2
  CL3_Verify_InferLeaves_3 CL3_Verify_InferLeaves_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun suc th = REWRITE_RULE [GSYM ADD1] th;

(* Lean: ConLeche.inferTypeCore_WScoped  Verify_InferLeaves.lean:657 *)
Theorem CL_inferTypeCore_WScoped:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d:num) (e:CL_Expr) (t:CL_Expr).
       CL_inferTypeCore mode eager env fuel d e = CL_Except_ok t ==>
       CL_Expr_WScoped d e ==>
       CL_Expr_WScoped d t)
Proof
  rpt gen_tac >> strip_tac >> (Induct_on `fuel`
  >- simp [CL_inferTypeCore_zero]) >>
  rpt gen_tac >> disch_tac >> disch_tac >> Cases_on `e` >>
  gvs [CL_Expr_WScoped_def]
  >- gvs [(suc CL_inferTypeCore_succ), CL_inferBody_CheckM_def]
  >- (gvs [(suc CL_inferTypeCore_succ), CL_inferBody_CheckM_def, AllCaseEqs()] >>
      metis_tac [CL_Expr_WScoped_mono, LESS_IMP_LESS_OR_EQ])
  >- gvs [(suc CL_inferTypeCore_succ), CL_inferBody_CheckM_def, CL_Expr_WScoped_def]
  >- (gvs [(suc CL_inferTypeCore_succ), CL_inferBody_CheckM_def, CL_Except_bind_simps,
           AllCaseEqs()] >>
      irule CL_Expr_WScoped_of_not_hasFvar >>
      simp [CL_Expr_hasFvar_instantiateLevelParams] >>
      fs [CL_EnvWF_def, CL_ConstWF_def] >> metis_tac [CL_Env_findQ_mem])
  >- (drule (suc CL_inferTypeCore_app_inv) >> strip_tac >> gvs [] >>
      `CL_Expr_WScoped d (CL_Expr_forallE ty' body')` by
        metis_tac [CL_whnf_WScoped] >>
      fs [CL_Expr_WScoped_def] >> metis_tac [CL_Expr_WScoped_instantiate1_gen])
  >- (drule (suc CL_inferTypeCore_lam_inv) >> strip_tac >>
      gvs [CL_Expr_WScoped_def] >>
      metis_tac [suc CL_Expr_WScoped_instantiate1, suc CL_WScoped_abstract1])
  >- (drule (suc CL_inferTypeCore_forall_inv) >> strip_tac >> gvs [CL_Expr_WScoped_def])
  >- (drule (suc CL_inferTypeCore_letE_inv) >> strip_tac >>
      metis_tac [CL_Expr_WScoped_instantiate1_gen])
  >- (rename1 `CL_Expr_lit lit` >> Cases_on `lit` >>
      gvs [(suc CL_inferTypeCore_succ), CL_inferBody_CheckM_def, CL_Expr_WScoped_def,
           AllCaseEqs()])
  >- (drule (suc CL_inferTypeCore_proj_inv) >> strip_tac >> gvs [] >>
      `CL_Expr_WScoped d te` by metis_tac [CL_whnf_WScoped] >>
      metis_tac [CL_projEntry_typeAt_WScoped, CL_Expr_WScoped_getAppArgs])
QED
