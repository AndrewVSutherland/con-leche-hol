Theory CL3_Verify_Cached_NestPosC_24
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Env CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_CheckerBase CLT_Kernel_ExprOps CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Cached_StateC
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
  CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2 CL3_Verify_Cached_NestPosC_3
  CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5 CL3_Verify_Cached_NestPosC_6
  CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8 CL3_Verify_Cached_NestPosC_9
  CL3_Verify_Cached_NestPosC_10 CL3_Verify_Cached_NestPosC_11 CL3_Verify_Cached_NestPosC_12
  CL3_Verify_Cached_NestPosC_13 CL3_Verify_Cached_NestPosC_14 CL3_Verify_Cached_NestPosC_15
  CL3_Verify_Cached_NestPosC_16 CL3_Verify_Cached_NestPosC_17 CL3_Verify_Cached_NestPosC_18
  CL3_Verify_Cached_NestPosC_19 CL3_Verify_Cached_NestPosC_20 CL3_Verify_Cached_NestPosC_21
  CL3_Verify_Cached_NestPosC_22 CL3_Verify_Cached_NestPosC_23
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem unwrapOr_state_ok[local]:
  CL_unwrapOr opt err s = CL_Except_ok (a,s') <=> opt = SOME a /\ s' = s
Proof
  Cases_on `opt` >> simp [CL_unwrapOr_def, CL_StateT_pure_apply, CL_StateT_throw_apply] >>
  metis_tac []
QED

(* Lean: ConLeche.Cached.blockNestCtxS_spec  Verify_Cached_NestPosC.lean:701 *)
Theorem CL_Cached_blockNestCtxS_spec:
  !(mode:CL_CheckMode) (env:CL_Env).
    CL_EnvWF env ==>
    (!(p:CL_BlockShape).
       (!(ms:CL_MemberShape). MEM ms p.members ==> ~CL_Expr_hasFvar ms.cvT.type) ==>
       (!(cv:CL_ConstantVal). MEM cv (CL_BlockShape_formers p) ==> CL_Expr_WScoped 0 cv.type) ==>
       (!(s0:CL_Cached_CState).
          CL_Cached_CSOK mode F env s0 ==>
          CL_Triple_CheckCM (CL_blockNestCtx_CheckCM p (CL_Env_findQ env)) (\(s:CL_Cached_CState). s = s0)
            (\(v:CL_NestCtx # CL_Expr list) (s':CL_Cached_CState).
               CL_Cached_CSOK mode F env s' /\
               CL_Cached_Runs (CL_blockNestCtx_FueledM p (CL_Env_findQ env)) v /\
               CL_NestCtxOk (FST v) /\
               CL_Cached_HolesOk (CL_NestCtx_hiAt (FST v) 0) (SND v) /\
               CL_Cached_AllWS (CL_NestCtx_hiAt (FST v) 0) (FST v).params /\
               LENGTH (FST v).params = (FST v).nP /\
               CL_nestHoles (FST v) = SOME (SND v) /\
               (FST v).nP = p.nP)))
Proof
  PURE_REWRITE_TAC [CL_Triple_CheckCM_run] >> BETA_TAC >>
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_blockNestCtx_CheckCM _ _ _ = _` mp_tac >>
  simp [CL_blockNestCtx_CheckCM_def, CL_StateT_bind_ok, unwrapOr_state_ok,
        CL_StateT_pure_apply] >>
  rpt strip_tac >> gvs [] >>
  rename1 `CL_openPisAtFvars _ _ _ = SOME pq` >>
  PairCases_on `pq` >> gvs [] >>
  `CL_NestCtxOk (CL_BlockShape_nestCtx p pq0 (CL_Env_findQ env)) /\
   CL_Cached_AllWS p.nP pq0 /\ LENGTH pq0 = p.nP` by
    (mp_tac (Q.SPEC `env` CL_Cached_blockNestCtx_ok) >>
     impl_tac >- (simp []) >>
     disch_then (qspec_then `p` mp_tac) >> impl_tac >- (simp []) >>
     disch_then (qspec_then `CL_BlockShape_formers p` mp_tac) >>
     impl_tac >- (simp []) >> metis_tac []) >>
  simp [CL_Cached_nestCtx_params_eq, CL_Cached_nestCtx_nP_eq] >>
  rpt conj_tac
  >- (simp [CL_Cached_Runs_def] >> qexists_tac `0` >>
      simp [CL_blockNestCtx_FueledM_def, CL_FueledM_bind_def,
            CL_unwrapOr_FueledM_def, CL_FueledM_pure_def, CL_Except_bind_simps])
  >- (irule CL_Cached_holesOk_nestHoles >>
      simp [CL_Cached_nestCtx_params_eq, CL_Cached_nestCtx_nP_eq])
  >- (irule CL_Cached_allWS_hiAt >>
      simp [CL_Cached_nestCtx_params_eq, CL_Cached_nestCtx_nP_eq])
QED
