Theory CL3_Verify_Cached_BlockRunC_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT3_Cached_CheckerC CLT_Kernel_Env CL_Kernel_ExprOps_1 CLT3_Kernel_CheckerBase
  CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Cached_StateC CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4
  CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8
  CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12
  CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16
  CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Kernel_Inductives_SumInstall_1 CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2
  CL3_Verify_Cached_NestPosC_3 CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5
  CL3_Verify_Cached_NestPosC_6 CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8
  CL3_Verify_Cached_NestPosC_9 CL3_Verify_Cached_NestPosC_10 CL3_Verify_Cached_NestPosC_11
  CL3_Verify_Cached_NestPosC_12 CL3_Verify_Cached_NestPosC_13 CL3_Verify_Cached_NestPosC_14
  CL3_Verify_Cached_NestPosC_15 CL3_Verify_Cached_NestPosC_16 CL3_Verify_Cached_NestPosC_17
  CL3_Verify_Cached_NestPosC_18 CL3_Verify_Cached_NestPosC_19 CL3_Verify_Cached_NestPosC_20
  CL3_Verify_Cached_NestPosC_21 CL3_Verify_Cached_NestPosC_22 CL3_Verify_Cached_NestPosC_23
  CL3_Verify_Cached_NestPosC_24 CL3_Verify_Cached_NestPosC_25 CL3_Verify_Cached_NestPosC_26
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_BlockRunC_1 CL3_Verify_Cached_BlockRunC_2
  CL3_Verify_Cached_BlockRunC_3 CL3_Verify_Mono_3 CLT3_Kernel_ExprOps
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality blockIdx_field_fuel_ok:
  !j mode env s nP fvs.
    CL_FueledM_ok
      (CL_checkStructFieldSortsI_FueledM (CL_fueledOpsM mode)
         env T F s nP fvs [] j)
Proof
  Induct >> simp [CL_checkStructFieldSortsI_FueledM_def, CL_FueledM_ok_pure] >>
  rpt gen_tac >>
  irule CL_FueledM_ok_bind >> conj_tac >-
    (gen_tac >> BETA_TAC >> irule CL_FueledM_ok_bind >> conj_tac >-
      (gen_tac >> BETA_TAC >> irule CL_FueledM_ok_bind >> conj_tac >-
        simp [] >>
       simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
       metis_tac [CL_ensureSortCore_mono]) >>
     simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
     metis_tac [CL_inferTypeCore_mono]) >>
  Cases_on `oEL j fvs` >>
  simp [CL_unwrapOr_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Triviality blockIdx_list_fuel_ok:
  !l mode env p.
    CL_FueledM_ok (CL_checkBlockIdxSorts_FueledM (CL_fueledOpsM mode) env p l)
Proof
  Induct >> simp [CL_checkBlockIdxSorts_FueledM_def, CL_FueledM_ok_pure] >>
  rpt gen_tac >> BETA_TAC >> irule CL_FueledM_ok_bind >> conj_tac >-
    (gen_tac >> BETA_TAC >> irule CL_FueledM_ok_bind >> simp [blockIdx_field_fuel_ok]) >>
  Cases_on `CL_openPisAtFvars (p.nP + h.nIdx) h.cvT.type 0` >>
  simp [CL_unwrapOr_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

(* The opener lemma uses the trusted T3 projection, whereas FvsWS uses T2. *)
Triviality blockIdx_fvarTypeD_eq:
  CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD = CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD
Proof
  simp [FUN_EQ_THM] >> Cases >>
  simp [CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def,
        CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.Cached.checkBlockIdxSortsS_spec  Verify_Cached_BlockRunC.lean:190 *)
Theorem CL_Cached_checkBlockIdxSortsS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(p:CL_BlockShape) (l:CL_MemberShape list) (s0:CL_Cached_CState).
       (!(x:CL_MemberShape). MEM x l ==> CL_Expr_WScoped 0 x.cvT.type) ==>
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_checkBlockIdxSorts_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env p l)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs (CL_checkBlockIdxSorts_FueledM (CL_fueledOpsM CL_CheckMode_verified) env p l) v))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `l` >-
    simp [CL_Triple_CheckCM_run, CL_checkBlockIdxSorts_CheckCM_def,
          CL_checkBlockIdxSorts_FueledM_def, CL_StateT_pure_apply,
          CL_Cached_Runs_pure, GSYM AND_IMP_INTRO] >>
  qx_gen_tac `ms` >> rename1 `ms::rest` >>
  simp [CL_Triple_CheckCM_run, CL_checkBlockIdxSorts_CheckCM_def,
        CL_checkBlockIdxSorts_FueledM_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >>
  Cases_on `CL_openPisAtFvars (p.nP + ms.nIdx) ms.cvT.type 0` >>
  simp [CL_unwrapOr_def, CL_StateT_bind_ok, CL_StateT_throw_apply,
        CL_StateT_pure_apply, CL_unwrapOr_FueledM_def] >>
  rename1 `CL_openPisAtFvars _ _ _ = SOME tq` >> PairCases_on `tq` >>
  simp [] >> strip_tac >>
  rename1 `CL_checkBlockIdxSorts_CheckCM _ env p rest sMid = _` >>
  `CL_Cached_FvsWS p.nP (DROP p.nP tq0)` by
    (PURE_REWRITE_TAC [CL_Cached_FvsWS_def] >>
     metis_tac [REWRITE_RULE [blockIdx_fvarTypeD_eq]
                   CL_Cached_openers_drop_fvarTypeD_WScoped]) >>
  `CL_Cached_CSOK CL_CheckMode_verified F env sMid /\
   CL_Cached_Runs
     (CL_checkStructFieldSortsI_FueledM (CL_fueledOpsM CL_CheckMode_verified)
        env T F p.resSort p.nP (DROP p.nP tq0) [] ms.nIdx) ()` by
    metis_tac [REWRITE_RULE [CL_Triple_CheckCM_run] CL_Cached_checkStructFieldSortsIS_spec] >>
  `CL_Cached_CSOK CL_CheckMode_verified F env s' /\
   CL_Cached_Runs (CL_checkBlockIdxSorts_FueledM (CL_fueledOpsM CL_CheckMode_verified) env p rest) ()`
    by (fs [CL_Triple_CheckCM_run] >> metis_tac []) >>
  simp [CL_Cached_FueledM_pure_bind_eq, CL_FueledM_ok_bind,
        blockIdx_field_fuel_ok, blockIdx_list_fuel_ok] >>
  irule CL_Cached_Runs_bind >>
  simp [blockIdx_field_fuel_ok, blockIdx_list_fuel_ok]
QED
