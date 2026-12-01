Theory CL3_Verify_Cached_NestPosC_20
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Level CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Cached_CheckerC CLT_Kernel_Env CLT3_Kernel_CheckerBase CLT_Verify_EnvWF
  CLT_Verify_Shift CLT3_Cached_StateC CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2
  CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6
  CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10
  CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14
  CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18
  CL3_Verify_BridgeDecl_19 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3
  CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7
  CL3_Verify_Cached_Grind_8 CL3_Kernel_Inductives_SumInstall_1 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2
  CL3_Verify_Cached_NestPosC_3 CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5
  CL3_Verify_Cached_NestPosC_6 CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8
  CL3_Verify_Cached_NestPosC_9 CL3_Verify_Cached_NestPosC_10 CL3_Verify_Cached_NestPosC_11
  CL3_Verify_Cached_NestPosC_12 CL3_Verify_Cached_NestPosC_13 CL3_Verify_Cached_NestPosC_14
  CL3_Verify_Cached_NestPosC_15 CL3_Verify_Cached_NestPosC_16 CL3_Verify_Cached_NestPosC_17
  CL3_Verify_Cached_NestPosC_18 CL3_Verify_Cached_NestPosC_19 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Runs.bind combines fuel witnesses using monotonicity. *)
Theorem nest_sorts_unwrap_ok[local]:
  !opt err. CL_FueledM_ok (CL_unwrapOr_FueledM opt err)
Proof
  Cases >> simp [CL_unwrapOr_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem nest_sorts_lift_ok[local]:
  !str opt. CL_FueledM_ok (CL_liftFueled_FueledM str opt)
Proof
  gen_tac >> Cases >>
  simp [CL_liftFueled_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem nest_sorts_ops_ok[local]:
  (!mode env d e. CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e)) /\
  (!mode env d e. CL_FueledM_ok ((CL_fueledOpsM mode).ensureSort env d e))
Proof
  simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
  metis_tac [CL_inferTypeCore_mono, CL_ensureSortCore_mono]
QED

Theorem nest_struct_sorts_ok[local]:
  !j mode env ip large s d fvs idx.
    CL_FueledM_ok (CL_checkStructFieldSortsI_FueledM (CL_fueledOpsM mode) env ip large s d fvs idx j)
Proof
  Induct >> simp [Once CL_checkStructFieldSortsI_FueledM_def, CL_FueledM_ok_pure, LET_THM] >>
  rpt strip_tac >>
  rpt (FIRST [irule CL_FueledM_ok_bind,
              CHANGED_TAC (asm_simp_tac (srw_ss()) [nest_sorts_unwrap_ok, nest_sorts_lift_ok,
                                                nest_sorts_ops_ok, CL_FueledM_ok_throw]),
              conj_tac, gen_tac, IF_CASES_TAC])
QED

Theorem nest_abs_sorts_ok[local]:
  !cs mode env ctx os.
    CL_FueledM_ok (CL_checkAbsCtorSorts_FueledM (CL_fueledOpsM mode) env ctx cs os)
Proof
  Induct >> rpt gen_tac >> Cases_on `os` >>
  simp [Once CL_checkAbsCtorSorts_FueledM_def, CL_FueledM_ok_pure, LET_THM] >>
  rpt (FIRST [irule CL_FueledM_ok_bind,
              CHANGED_TAC (asm_simp_tac (srw_ss()) [nest_sorts_unwrap_ok, nest_struct_sorts_ok,
                                                CL_FueledM_ok_throw]),
              conj_tac, gen_tac, IF_CASES_TAC])
QED

Theorem nest_all_sorts_ok[local]:
  !css mode env ctx oss.
    CL_FueledM_ok (CL_checkAbsCtorSortsAll_FueledM (CL_fueledOpsM mode) env ctx css oss)
Proof
  Induct >> rpt gen_tac >> Cases_on `oss` >>
  simp [Once CL_checkAbsCtorSortsAll_FueledM_def, CL_FueledM_ok_pure] >>
  irule CL_FueledM_ok_bind >> simp [nest_abs_sorts_ok]
QED

Theorem nest_sorts_struct_run[local]:
  !env ctx c fvs s0 v s1.
    CL_EnvWF env /\ CL_Cached_CSOK CL_CheckMode_verified F env s0 /\
    CL_Cached_FvsWS (CL_NestCtx_hiAt ctx 0) fvs /\
    CL_checkStructFieldSortsI_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
      env (CL_Level_isEquiv ctx.sort CL_Level_zero = SOME T) F ctx.sort
      (CL_NestCtx_hiAt ctx 0) fvs [] c s0 = CL_Except_ok (v,s1) ==>
    CL_Cached_CSOK CL_CheckMode_verified F env s1 /\
    CL_Cached_Runs (CL_checkStructFieldSortsI_FueledM (CL_fueledOpsM CL_CheckMode_verified)
      env (CL_Level_isEquiv ctx.sort CL_Level_zero = SOME T) F ctx.sort
      (CL_NestCtx_hiAt ctx 0) fvs [] c) v
Proof
  rpt gen_tac >> strip_tac >>
  (fn g =>
    let
      val t = Q.SPEC `env` (REWRITE_RULE [CL_Triple_CheckCM_run] CL_Cached_checkStructFieldSortsIS_spec)
      val t = MP t (ASSUME ``CL_EnvWF env``)
      val t = Q.SPECL [`CL_Level_isEquiv ctx.sort CL_Level_zero = SOME T`, `F`,
        `ctx.sort`, `CL_NestCtx_hiAt ctx 0`, `fvs`, `[]`] t
      val t = MP t (ASSUME ``CL_Cached_FvsWS (CL_NestCtx_hiAt ctx 0) fvs``)
      val t = Q.SPECL [`c`, `s0`] t
      val t = MP t (ASSUME ``CL_Cached_CSOK CL_CheckMode_verified F env s0``)
      val t = Q.SPECL [`v`, `s1`] t
    in (mp_tac t >> simp []) g end)
QED

Theorem nest_sorts_pure_bind[local]:
  CL_FueledM_bind (CL_FueledM_pure a) k = k a
Proof
  simp [FUN_EQ_THM, CL_FueledM_bind_def, CL_FueledM_pure_def, CL_Except_bind_simps]
QED

(* Lean: ConLeche.Cached.checkAbsCtorSortsS_spec  Verify_Cached_NestPosC.lean:592 *)
Theorem CL_Cached_checkAbsCtorSortsS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(ctx:CL_NestCtx) (cs:(CL_ConstantVal # num) list) (os:(CL_NestFieldKind list # CL_Expr) list) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Cached_ListAll (CL_Cached_OutWS (CL_NestCtx_hiAt ctx 0)) os ==>
       CL_Triple_CheckCM
         (CL_checkAbsCtorSorts_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env ctx
            cs
            os)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs
              (CL_checkAbsCtorSorts_FueledM (CL_fueledOpsM CL_CheckMode_verified) env ctx cs os)
              v))
Proof
  gen_tac >> disch_tac >> gen_tac >>
  simp [CL_Triple_CheckCM_run] >> Induct_on `cs` >>
  gen_tac >> Cases_on `os` >>
  simp [Once CL_checkAbsCtorSorts_CheckCM_def, Once CL_checkAbsCtorSorts_FueledM_def,
        CL_StateT_pure_apply, CL_Cached_Runs_pure_eq, LET_THM,
        CL_Cached_ListAll_cons_eq, CL_Cached_OutWS_def] >>
  rpt strip_tac >>
  Cases_on `CL_Expr_allLevelParamsDefined ctx.lps (SND h')` >>
  gvs [CL_StateT_bind_ok, CL_StateT_throw_apply] >>
  Cases_on `CL_openPisAtFvars (SND h) (SND h') (CL_NestCtx_hiAt ctx 0)` >>
  gvs [CL_unwrapOr_def, CL_unwrapOr_FueledM_def, CL_StateT_pure_apply,
       CL_StateT_throw_apply, nest_sorts_pure_bind] >>
  PairCases_on `x` >> gvs [] >>
  drule_all CL_Cached_fvsWS_openPis >> strip_tac >>
  drule_all nest_sorts_struct_run >> strip_tac >>
  first_x_assum (qspecl_then [`t`, `s1'`] (drule_all_then strip_assume_tac)) >>
  simp [] >>
  irule CL_Cached_Runs_bind >> simp [nest_struct_sorts_ok, nest_abs_sorts_ok] >>
  qexists_tac `()` >> gvs [oneTheory.one]
QED

(* Lean: ConLeche.Cached.checkAbsCtorSortsAllS_spec  Verify_Cached_NestPosC.lean:619 *)
Theorem CL_Cached_checkAbsCtorSortsAllS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(ctx:CL_NestCtx) (css:(CL_ConstantVal # num) list list) (oss:(CL_NestFieldKind list # CL_Expr) list list) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Cached_ListAll (CL_Cached_ListAll (CL_Cached_OutWS (CL_NestCtx_hiAt ctx 0))) oss ==>
       CL_Triple_CheckCM
         (CL_checkAbsCtorSortsAll_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env
            ctx
            css
            oss)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs
              (CL_checkAbsCtorSortsAll_FueledM (CL_fueledOpsM CL_CheckMode_verified) env ctx css oss)
              v))
Proof
  gen_tac >> disch_tac >> gen_tac >>
  simp [CL_Triple_CheckCM_run] >> Induct_on `css` >>
  gen_tac >> Cases_on `oss` >>
  simp [Once CL_checkAbsCtorSortsAll_CheckCM_def, Once CL_checkAbsCtorSortsAll_FueledM_def,
        CL_StateT_pure_apply, CL_Cached_Runs_pure_eq, CL_Cached_ListAll_cons_eq] >>
  rpt strip_tac >>
  gvs [CL_StateT_bind_ok] >>
  drule_all (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_checkAbsCtorSortsS_spec) >>
  strip_tac >>
  first_x_assum (qspec_then `t` (drule_all_then strip_assume_tac)) >>
  simp [] >>
  irule CL_Cached_Runs_bind >> simp [nest_abs_sorts_ok, nest_all_sorts_ok] >>
  qexists_tac `()` >> gvs [oneTheory.one]
QED
