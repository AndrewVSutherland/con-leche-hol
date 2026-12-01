Theory CL3_Verify_InferLeaves_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CL_Verify_Leaves_1 CL_Verify_Shift_1 CLT_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_Name
  CLT_Kernel_Name CL_Verify_InferLemmas_1 CLT_Verify_Inductives_NestedRead CLT_Kernel_ExprOps CLT3_Kernel_Core
  CLT_Kernel_CoreDefs CLT3_Kernel_Env CLT_Kernel_Basis_Names CL_Verify_InferLeaves_1 CL_Verify_InstLevels_1
  CLT_Kernel_Level CL_Verify_EnvWF_1 CLT_Verify_EnvWF CLT_Verify_Shift CL_Verify_InstSpine_1
  CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2
  CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
  CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8
  CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12
  CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16
  CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2 CL3_Verify_InferLeaves_3 CL3_Verify_InferLeaves_4
  CL3_Verify_InferLeaves_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.inferTypeCore_fvarLeaves  Verify_InferLeaves.lean:764 *)
Theorem CL_inferTypeCore_fvarLeaves:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d:num) (e:CL_Expr) (t:CL_Expr).
       CL_inferTypeCore mode eager env fuel d e = CL_Except_ok t ==>
       CL_Expr_WScoped d e ==>
       (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves t) ==> MEM l (CL_Expr_fvarLeaves e)))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `fuel`
  >- simp [CL_inferTypeCore_zero] >>
  gen_tac >> Cases_on `e` >> PURE_REWRITE_TAC [ADD1] >>
  rpt (gen_tac ORELSE disch_tac)
  >- fs [CL_inferTypeCore_succ, CL_inferBody_CheckM_def]
  >- fs [CL_inferTypeCore_succ, CL_inferBody_CheckM_def,
         CL_Expr_WScoped_def, CL_Expr_fvarLeaves_def]
  >- gvs [CL_inferTypeCore_succ, CL_inferBody_CheckM_def, CL_Expr_fvarLeaves_def]
  >- (
    qpat_x_assum `CL_inferTypeCore _ _ _ _ _ (CL_Expr_const _ _) = _` mp_tac >>
    simp [CL_inferTypeCore_succ, CL_inferBody_CheckM_def, CL_Except_bind_simps] >>
    CASE_TAC >> simp [] >> IF_CASES_TAC >> simp [CL_Except_bind_simps] >>
    strip_tac >> gvs [] >>
    imp_res_tac CL_Env_findQ_mem >>
    `~CL_Expr_hasFvar (CL_ConstantInfo_toConstantVal x).type` by
      fs [CL_EnvWF_def, CL_ConstWF_def] >>
    fs [CL_Expr_hasFvar_instantiateLevelParams,
        CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar])
  >- (
    drule_then strip_assume_tac CL_inferTypeCore_app_inv >>
    gvs [CL_Expr_WScoped_def, CL_Expr_fvarLeaves_def] >>
    drule_then strip_assume_tac CL_Expr_fvarLeaves_instantiate1 >> simp [] >>
    disj1_tac >> first_x_assum irule >>
    qexistsl_tac [`d`, `tf`] >> simp [] >>
    drule_then (drule_then mp_tac) CL_whnf_fvarLeaves >>
    simp [CL_Expr_fvarLeaves_def])
  >- (
    drule_then strip_assume_tac CL_inferTypeCore_lam_inv >>
    gvs [CL_Expr_WScoped_def, CL_Expr_fvarLeaves_def] >>
    rename1 `CL_inferTypeCore mode eager env fuel (d + 1)
                      (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) = CL_Except_ok bt` >>
    `CL_Expr_WScoped (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)` by
      metis_tac [CL_Expr_WScoped_instantiate1] >>
    `CL_Expr_WScoped (d + 1) bt` by metis_tac [CL_inferTypeCore_WScoped] >>
    drule_all_then strip_assume_tac CL_Expr_fvarLeaves_abstract1_ne >>
    `MEM l (CL_Expr_fvarLeaves (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0))` by
      metis_tac [] >>
    drule_then strip_assume_tac CL_Expr_fvarLeaves_instantiate1 >>
    gvs [CL_Expr_fvarLeaves_def] >> metis_tac [pairTheory.FST])
  >- (
    drule_then strip_assume_tac CL_inferTypeCore_forall_inv >>
    gvs [CL_Expr_fvarLeaves_def])
  >- (
    drule_then strip_assume_tac CL_inferTypeCore_letE_inv >>
    gvs [CL_Expr_WScoped_def, CL_Expr_fvarLeaves_def] >>
    rename1 `CL_inferTypeCore mode eager env fuel d
                      (CL_Expr_instantiate1 body value 0) = CL_Except_ok t` >>
    `CL_Expr_WScoped d (CL_Expr_instantiate1 body value 0)` by
      metis_tac [CL_Expr_WScoped_instantiate1_gen] >>
    `MEM l (CL_Expr_fvarLeaves (CL_Expr_instantiate1 body value 0))` by
      metis_tac [] >>
    drule_then strip_assume_tac CL_Expr_fvarLeaves_instantiate1 >> simp [])
  >- (
    rename1 `CL_inferTypeCore _ _ _ _ _ (CL_Expr_lit lit) = _` >>
    Cases_on `lit` >>
    fs [CL_inferTypeCore_succ, CL_inferBody_CheckM_def, CL_Expr_fvarLeaves_def,
        AllCaseEqs ()] >> gvs [CL_Expr_fvarLeaves_def])
  >- (
    drule_then strip_assume_tac CL_inferTypeCore_proj_inv >>
    gvs [CL_Expr_WScoped_def, CL_Expr_fvarLeaves_def] >>
    rename1 `CL_whnf mode eager env fuel d tpe = CL_Except_ok te` >>
    rename1 `CL_Env_findProjQ env sn i = SOME entry` >>
    rename1 `LENGTH us = LENGTH entry.levelParams` >>
    rename1 `CL_inferTypeCore _ _ _ (_ + 1) _ (CL_Expr_proj _ _ pe) = _` >>
    `!a. MEM a (CL_Expr_fvarLeaves te) ==> MEM a (CL_Expr_fvarLeaves pe)` by
      metis_tac [CL_whnf_fvarLeaves] >>
    `CL_ProjEntry_typeAt entry us (CL_Expr_getAppArgs te) pe =
      CL_Expr_instSpine (CL_Expr_getAppArgs te ++ [pe]) entry.numParams
        (CL_Expr_instantiateLevelParams entry.levelParams us entry.body)` by
      metis_tac [CL_ProjEntry_typeAt_eq_instSpine] >>
    fs [] >> drule_then strip_assume_tac CL_fvarLeaves_instSpine
    >- metis_tac [CL_projEntry_body_hasFvar, CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar, MEM] >>
    fs [MEM_APPEND] >> metis_tac [CL_fvarLeaves_getAppArgs])
QED
