Theory CL3_Verify_EnvExt_Whnf_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT3_Kernel_Name CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level
  CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_CoreDefs
  CLT_Kernel_ExprOps CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_EnvExt_Reads_1 CL3_Verify_EnvExt_Reads_2
  CL3_Verify_EnvExt_Reads_3 CL3_Verify_EnvExt_Reads_4 CL3_Verify_EnvExt_Reads_5 CL3_Verify_EnvExt_Rel_1
  CL3_Verify_EnvExt_Rel_2 CL3_Verify_EnvExt_Rel_3 CL3_Verify_EnvExt_Whnf_1 CL3_Verify_EnvExt_Whnf_2
  CL3_Verify_EnvExt_Whnf_3 CL3_Verify_EnvExt_Whnf_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

local
  fun bind_with pred =
    match_mp_tac (REWRITE_RULE [AND_IMP_INTRO]
      (Q.ISPECL [‘CL_Verify_Res env1’, pred] CL_Verify_Rel_bind)) >> conj_tac
  val bind_res = bind_with ‘CL_Verify_Res env1’
  val bind_tt = bind_with ‘CL_Verify_TT’
  val kr = fs [CL_Verify_KR_def]
  val result = simp [CL_Verify_Rel_ok, CL_Verify_Rel_err,
    CL_Verify_res_sort, CL_Except_bind_simps]
  fun bind_step bind prove_input =
    bind >- prove_input >> rpt strip_tac >> CONV_TAC (DEPTH_CONV BETA_CONV)
  val from_kr = bind_step bind_res kr
  val open_res = metis_tac [CL_Verify_res_open]
  val inst_res = metis_tac [CL_Verify_res_instantiate1]
  val res_cases = [CL_Verify_res_app, CL_Verify_res_forall,
    CL_Verify_res_lam, CL_Verify_res_let, CL_Verify_res_proj,
    CL_Verify_res_const, CL_Verify_res_fvar]
  fun intro_body def =
    Cases_on ‘e’ >> strip_tac >> fs (def :: res_cases) >> TRY result
  val constant_case =
    rename1 ‘IS_SOME (CL_Env_findQ env1 name)’ >> rename1 ‘LENGTH levels’ >>
    qspecl_then [‘env1’, ‘env2’] drule CL_Verify_inferConst_rel >>
    disch_then (qspecl_then [‘name’, ‘levels’] mp_tac) >>
    simp [CL_Except_bind_simps]
  val literal_case =
    rename1 ‘CL_Verify_Res env1 (CL_Expr_lit lv)’ >> Cases_on ‘lv’ >> fs [CL_inferBody_CheckM_def, CL_inferBodyIO_CheckM_def] >>
    (drule_all_then (fn th => simp [th]) CL_Verify_natLit_of_res ORELSE
     drule_all_then (fn th => simp [th]) CL_Verify_strLit_of_res) >>
    irule CL_Verify_Rel_ite >>
    fs [CL_Verify_Rel_ok, CL_Verify_Rel_err, CL_Verify_res_const,
        CL_Verify_Res_def, CL_Expr_constsResolve_def]
  val ensure_sort = irule CL_Verify_ensureSort_rel >> asm_rewrite_tac []
  val opened_infer = bind_step bind_res (kr >> open_res)
  val forall_case =
    from_kr >> from_kr >> Cases_on ‘y'’ >> result >>
    opened_infer >> bind_step bind_tt ensure_sort >> result
  val lambda_body =
    opened_infer >> irule CL_Verify_Rel_ok >>
    asm_simp_tac (srw_ss()) [CL_Verify_res_forall, CL_Verify_res_abstract1]
  val proj_lookup = qexistsl_tac [‘head’, ‘idx’] >> asm_rewrite_tac []
  val projection_case =
    from_kr >> from_kr >>
    rename1 ‘CL_Verify_Res env1 te’ >>
    ‘CL_Verify_Res env1 (CL_Expr_getAppFn te)’ by
      metis_tac [CL_Verify_res_getAppFn] >>
    Cases_on ‘CL_Expr_getAppFn te’ >> fs res_cases >> result >>
    rename1 ‘IS_SOME (CL_Env_findQ env1 head)’ >>
    ‘!i. CL_Env_findProjQ env2 head i = CL_Env_findProjQ env1 head i’ by
      metis_tac [CL_Verify_EnvExt_findProj] >>
    asm_rewrite_tac [] >>
    rename1 ‘CL_Env_findProjQ env1 head idx’ >>
    Cases_on ‘CL_Env_findProjQ env1 head idx’ >> result >>
    irule CL_Verify_Rel_ite >> strip_tac >> result >> rpt strip_tac >>
    bind_step bind_tt
      (irule CL_Verify_checkProjGuard_rel >>
       rpt conj_tac >> TRY proj_lookup >> kr) >>
    irule CL_Verify_Rel_ok >>
    irule CL_Verify_res_typeAt >>
    rpt conj_tac >> TRY proj_lookup >>
    fs [CL_Verify_EnvExt_def] >>
    rpt strip_tac >> metis_tac [CL_Verify_res_getAppArgs]
in

(* Lean: ConLeche.Verify.inferBody_rel  Verify_EnvExt_Whnf.lean:703 *)
Theorem CL_Verify_inferBody_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    CL_Verify_EnvExt env1 env2 ==>
    (!(d:num) (e:CL_Expr).
       CL_Verify_Res env1 e ==>
       CL_Verify_Rel (CL_Verify_Res env1) (CL_inferBody_CheckM r2 env2 d e)
         (CL_inferBody_CheckM r1 env1 d e))
Proof
  rpt gen_tac >> disch_tac >> disch_tac >> rpt gen_tac >>
  intro_body CL_inferBody_CheckM_def
  >~ [‘CL_Env_findQ env2 _’] >- constant_case
  >~ [‘CL_inferBody_CheckM _ _ _ (CL_Expr_lit _)’] >- literal_case
  >~ [‘CL_Except_ok (CL_Expr_sort (CL_Level_imax _ _))’] >- forall_case
  >~ [‘CL_Except_ok (CL_Expr_forallE _ _)’] >-
    (from_kr >> from_kr >> Cases_on ‘y'’ >> result >> lambda_body)
  >~ [‘CL_defeqArg_CheckM _ _ _ _ _’] >-
    (from_kr >> from_kr >> Cases_on ‘y'’ >> result >> fs res_cases >>
     from_kr >>
     bind_step bind_tt (rw [CL_defeqArg_CheckM_def] >> kr) >>
     Cases_on ‘y''’ >> result >> irule CL_Verify_Rel_ok >> inst_res)
  >~ [‘CL_checkProjGuard_CheckM _ _ _ _ _’] >- projection_case
  >~ [‘CL_ensureSort_CheckM _ _ _ _’] >-
    (from_kr >> bind_step bind_tt ensure_sort >> from_kr >>
     bind_step bind_tt kr >> Cases_on ‘y'''’ >> result >> kr >> inst_res)
  >~ [‘if _ then CL_Except_ok _ else _’] >-
    (irule CL_Verify_Rel_ite >> asm_simp_tac (srw_ss())
      [CL_Verify_Rel_ok, CL_Verify_Rel_err])
QED

(* Lean: ConLeche.Verify.inferBodyIO_rel  Verify_EnvExt_Whnf.lean:777 *)
Theorem CL_Verify_inferBodyIO_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    CL_Verify_EnvExt env1 env2 ==>
    (!(d:num) (e:CL_Expr).
       CL_Verify_Res env1 e ==>
       CL_Verify_Rel (CL_Verify_Res env1) (CL_inferBodyIO_CheckM (CL_CoreFns_ioView_CheckM r2) env2 d e)
         (CL_inferBodyIO_CheckM (CL_CoreFns_ioView_CheckM r1) env1 d e))
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  drule_then strip_assume_tac CL_Verify_KR_ioView >> rpt gen_tac >>
  intro_body CL_inferBodyIO_CheckM_def
  >~ [‘CL_Env_findQ env2 _’] >- constant_case
  >~ [‘CL_inferBodyIO_CheckM _ _ _ (CL_Expr_lit _)’] >- literal_case
  >~ [‘CL_Except_ok (CL_Expr_sort (CL_Level_imax _ _))’] >- forall_case
  >~ [‘CL_Except_ok (CL_Expr_forallE _ _)’] >- lambda_body
  >~ [‘CL_Except_ok (CL_Expr_instantiate1 _ _ _)’] >-
    (from_kr >> from_kr >> Cases_on ‘y'’ >> result >> fs res_cases >>
     irule CL_Verify_Rel_ok >> inst_res)
  >~ [‘CL_checkProjGuard_CheckM _ _ _ _ _’] >- projection_case
  >~ [‘CL_Expr_instantiate1 _ _ _’] >- (kr >> inst_res)
  >~ [‘if _ then CL_Except_ok _ else _’] >-
    (irule CL_Verify_Rel_ite >> asm_simp_tac (srw_ss())
      [CL_Verify_Rel_ok, CL_Verify_Rel_err])
QED

end
