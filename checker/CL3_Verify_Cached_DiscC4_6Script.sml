Theory CL3_Verify_Cached_DiscC4_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_FEnv
  CLT3_Kernel_Error CLT3_Kernel_Env CLT3_Cached_CoreC CLT3_Cached_ExprOpsC CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Kernel_ExprOps CLT3_Kernel_Expr CLT_Kernel_Env CL_Kernel_Name_1 CLT_Verify_Shift CLT3_Cached_StateC
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2
  CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5 CL3_Verify_Cached_DiscC1_6
  CL3_Verify_Cached_DiscC1_7 CL3_Verify_Cached_DiscC1_8 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2
  CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6
  CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10
  CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14
  CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18
  CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20 CL3_Kernel_Expr_1 CL3_Kernel_Expr_2
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_EnvBound_1 CL3_Verify_Cached_DiscC2_1
  CL3_Verify_Cached_DiscC2_2 CL3_Verify_Cached_DiscC2_3 CL3_Verify_Cached_DiscC2_4 CL3_Verify_Cached_DiscC2_5
  CL3_Verify_Cached_DiscC2_6 CL3_Verify_Cached_DiscC2_7 CL3_Verify_Cached_DiscC2_8 CL3_Verify_Cached_DiscC2_9
  CL3_Verify_Cached_DiscC4_1 CL3_Verify_Cached_DiscC4_2 CL3_Verify_Cached_DiscC4_3 CL3_Verify_Cached_DiscC4_5
  CL_Verify_InferLemmas_1 CLT3_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.reduceProjCoreC_spec  Verify_Cached_DiscC4.lean:299 *)
Theorem CL_Cached_reduceProjCoreC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (sn:CL_Name) (ip:num) (i:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM (CL_Cached_reduceProjCoreI mode (CL_mkFEnv env) eager f d sn ip i)
         (\(s:CL_Cached_CState). s = s0)
         (\(oo:CL_Expr option) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_reduceProjCore_FueledM mode (CL_fueledFns mode eager env) env d sn ip i) oo /\
            CL_Cached_OptWS d oo))
Proof
  simp [CL_Triple_CheckCM_run] >> rpt strip_tac >>
  fs [Once CL_Cached_reduceProjCoreI_def, Once CL_StateT_bind_ok] >>
  drule_all (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run]
    CL_Cached_projLitToCtorC_spec) >> strip_tac >>
  qpat_x_assum `CL_Cached_Runs _ _` mp_tac >>
  simp [CL_Cached_Runs_def] >> strip_tac >>
  fs [CL_StateT_bind_pure, CL_mkFEnv_findProjQ, CL_Expr_getAppArgsC_spec,
      CL_Expr_mkBvar_eq, CL_Cached_projCertAtF_mkFEnv, LET_THM] >>
  Cases_on `CL_Env_findProjQ env sn ip` >> gvs [CL_StateT_pure_apply] >>
  TRY (Cases_on `CL_Expr_getAppFn e'` >> gvs [CL_StateT_pure_apply]) >>
  rpt (qpat_x_assum `(if _ then _ else _) _ = CL_Except_ok _`
    (fn th => mp_tac th >> IF_CASES_TAC >> strip_tac >> gvs [CL_StateT_pure_apply])) >>
  simp [CL_reduceProjCore_FueledM_def, CL_Cached_Runs_def, CL_Cached_OptWS_def] >>
  TRY (conj_tac) >>
  TRY (qexists_tac `FF` >> fs [CL_FueledM_bind_def, CL_FueledM_pure_def,
                                CL_Except_bind_def] >>
       (rpt IF_CASES_TAC) >> fs [] >> metis_tac []) >>
  `ip + x.numParams < LENGTH (CL_Expr_getAppArgs e')` by decide_tac >>
  metis_tac [CL_Expr_WScoped_getAppArgs, CL_getD_mem]
QED
