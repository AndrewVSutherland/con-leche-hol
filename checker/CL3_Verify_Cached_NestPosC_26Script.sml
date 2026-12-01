Theory CL3_Verify_Cached_NestPosC_26
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Cached_CheckerC CLT_Kernel_ExprOps
  CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Cached_StateC
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2
  CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6
  CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10
  CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14
  CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18
  CL3_Verify_BridgeDecl_19 CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2 CL3_Verify_Cached_NestPosC_3
  CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5 CL3_Verify_Cached_NestPosC_6
  CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8 CL3_Verify_Cached_NestPosC_9
  CL3_Verify_Cached_NestPosC_10 CL3_Verify_Cached_NestPosC_11 CL3_Verify_Cached_NestPosC_12
  CL3_Verify_Cached_NestPosC_13 CL3_Verify_Cached_NestPosC_14 CL3_Verify_Cached_NestPosC_15
  CL3_Verify_Cached_NestPosC_16 CL3_Verify_Cached_NestPosC_17 CL3_Verify_Cached_NestPosC_18
  CL3_Verify_Cached_NestPosC_19 CL3_Verify_Cached_NestPosC_20 CL3_Verify_Cached_NestPosC_21
  CL3_Verify_Cached_NestPosC_22 CL3_Verify_Cached_NestPosC_23 CL3_Verify_Cached_NestPosC_24
  CL3_Verify_Cached_NestPosC_25 CL3_Verify_Mono_3 CL3_Kernel_Inductives_SumInstall_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* FueledM is a subtype in Lean. In HOL, show fuel monotonicity
   explicitly so the successful runs can be composed at a common fuel. *)
Theorem positivity_unwrap_monotone[local]:
  CL_FueledM_ok (CL_unwrapOr_FueledM x e) /\
  CL_FueledM_ok (CL_liftFueled_FueledM w x)
Proof
  Cases_on `x` >> simp [CL_unwrapOr_FueledM_def, CL_liftFueled_FueledM_def,
    CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem positivity_if_monotone[local]:
  CL_FueledM_ok a /\ CL_FueledM_ok b ==> CL_FueledM_ok (if c then a else b)
Proof
  Cases_on `c` >> simp []
QED

Theorem positivity_ctx_monotone[local]:
  CL_FueledM_ok (CL_blockNestCtx_FueledM p findQ)
Proof
  simp [CL_blockNestCtx_FueledM_def, CL_FueledM_ok_bind,
    positivity_unwrap_monotone, CL_FueledM_ok_pure]
QED

Theorem positivity_uniform_monotone[local]:
  CL_FueledM_ok (CL_nestUniform_FueledM ctx css)
Proof
  simp [CL_nestUniform_FueledM_def] >> CASE_TAC >>
  simp [CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem positivity_infer_monotone[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e) /\
  CL_FueledM_ok ((CL_fueledOpsM mode).ensureSort env d e)
Proof
  rw [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
  metis_tac [CL_inferTypeCore_mono, CL_ensureSortCore_mono]
QED

Theorem positivity_whnf_defeq_monotone[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).whnf env d e) /\
  CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d e e')
Proof
  rw [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
  metis_tac [CL_whnf_mono, CL_isDefEqCore_mono]
QED

fun fuel_mono_tac ths =
  rpt (CHANGED_TAC (asm_simp_tac (srw_ss())
         (ths @ [pairTheory.ELIM_UNCURRY, CL_FueledM_ok_pure, CL_FueledM_ok_throw,
                 positivity_infer_monotone, positivity_whnf_defeq_monotone,
                 positivity_unwrap_monotone])) ORELSE
       match_mp_tac CL_FueledM_ok_bind ORELSE
       match_mp_tac positivity_if_monotone ORELSE
       conj_tac ORELSE gen_tac ORELSE BasicProvers.TOP_CASE_TAC);

Theorem positivity_field_sorts_monotone[local]:
  !j prop large. CL_FueledM_ok
       (CL_checkStructFieldSortsI_FueledM (CL_fueledOpsM mode) env prop large s nP fvs args j)
Proof
  Induct >> simp [Once CL_checkStructFieldSortsI_FueledM_def] >> fuel_mono_tac []
QED

Theorem positivity_ctor_sorts_monotone[local]:
  !cs os. CL_FueledM_ok
       (CL_checkAbsCtorSorts_FueledM (CL_fueledOpsM mode) env ctx cs os)
Proof
  Induct >> Cases_on `os` >> simp [Once CL_checkAbsCtorSorts_FueledM_def] >>
  fuel_mono_tac [positivity_field_sorts_monotone]
QED

Theorem positivity_all_sorts_monotone[local]:
  !css oss. CL_FueledM_ok
       (CL_checkAbsCtorSortsAll_FueledM (CL_fueledOpsM mode) env ctx css oss)
Proof
  Induct >> Cases_on `oss` >> simp [Once CL_checkAbsCtorSortsAll_FueledM_def] >>
  fuel_mono_tac [positivity_ctor_sorts_monotone]
QED

Theorem positivity_whnfTelescope_monotone[local]:
  !n i e. CL_FueledM_ok (CL_whnfTelescope_FueledM (CL_fueledOpsM mode) env i n e)
Proof
  Induct >>
  simp [Once CL_whnfTelescope_FueledM_def] >>
  fuel_mono_tac []
QED

Theorem positivity_reducedFormer_monotone[local]:
  CL_FueledM_ok (CL_reducedFormer_FueledM (CL_fueledOpsM mode) env cv n)
Proof
  simp [Once CL_reducedFormer_FueledM_def] >>
  fuel_mono_tac [positivity_whnfTelescope_monotone]
QED

Theorem positivity_familyTelescope_monotone[local]:
  CL_FueledM_ok (CL_familyTelescope_FueledM (CL_fueledOpsM mode) env cv caps)
Proof
  simp [Once CL_familyTelescope_FueledM_def] >>
  fuel_mono_tac [positivity_reducedFormer_monotone]
QED

Theorem positivity_checkSpineAt_monotone[local]:
  !args t. CL_FueledM_ok (CL_checkSpineAt_FueledM (CL_fueledOpsM mode) env d t args)
Proof
  Induct >>
  simp [Once CL_checkSpineAt_FueledM_def] >>
  fuel_mono_tac []
QED

Theorem positivity_familyKeyCheck_monotone[local]:
  CL_FueledM_ok (CL_familyKeyCheck_FueledM (CL_fueledOpsM mode) env findQ d c us ds)
Proof
  simp [Once CL_familyKeyCheck_FueledM_def] >>
  fuel_mono_tac [positivity_familyTelescope_monotone, positivity_checkSpineAt_monotone]
QED

Theorem positivity_familyKeyChecks_monotone[local]:
  !cs. CL_FueledM_ok (CL_familyKeyChecks_FueledM (CL_fueledOpsM mode) env findQ d us ds cs)
Proof
  Induct >>
  simp [Once CL_familyKeyChecks_FueledM_def] >>
  fuel_mono_tac [positivity_familyKeyCheck_monotone]
QED

Theorem positivity_nestInstType_monotone[local]:
  CL_FueledM_ok (CL_nestInstType_FueledM ctx (CL_fueledOpsM mode) env hi key)
Proof
  simp [Once CL_nestInstType_FueledM_def] >>
  fuel_mono_tac [positivity_familyTelescope_monotone]
QED

Theorem positivity_nestFields_monotone[local]:
  (!prog d k e st. CL_FueledM_ok (rec prog d k e st)) ==>
  !n j e st. CL_FueledM_ok (CL_nestFields_FueledM rec prog base err n j e st)
Proof
  strip_tac >> Induct >>
  simp [Once CL_nestFields_FueledM_def] >>
  fuel_mono_tac []
QED

Theorem positivity_nestCtors_monotone[local]:
  (!crest prog d k e st. CL_FueledM_ok (rec crest prog d k e st)) ==>
  !cs st. CL_FueledM_ok (CL_nestCtors_FueledM ctx (CL_fueledOpsM mode) env rec prog hi us ds names holes cs st)
Proof
  strip_tac >> Induct >>
  simp [pairTheory.FORALL_PROD, Once CL_nestCtors_FueledM_def] >>
  fuel_mono_tac [positivity_nestFields_monotone]
QED

Theorem positivity_nestGrowGroup_monotone[local]:
  !cs grp. CL_FueledM_ok (CL_nestGrowGroup_FueledM ctx (CL_fueledOpsM mode) env hi us ds cs grp)
Proof
  Induct >>
  simp [Once CL_nestGrowGroup_FueledM_def] >>
  fuel_mono_tac [positivity_nestInstType_monotone]
QED

Theorem positivity_nestGroupCtors_monotone[local]:
  CL_FueledM_ok (CL_nestGroupCtors_FueledM ctx nPc cs)
Proof
  simp [CL_FueledM_ok_def, CL_nestGroupCtors_datF]
QED

Theorem positivity_nestFrame_monotone[local]:
  (!prog d k e st. CL_FueledM_ok (rec prog d k e st)) ==>
  CL_FueledM_ok (CL_nestFrame_FueledM ctx (CL_fueledOpsM mode) env rec prog hi us ds nPc grp st)
Proof
  strip_tac >>
  simp [Once CL_nestFrame_FueledM_def] >>
  fuel_mono_tac [positivity_familyKeyChecks_monotone, positivity_nestGroupCtors_monotone, positivity_nestCtors_monotone]
QED

Theorem positivity_nestContNew_monotone[local]:
  (!prog d k e st. CL_FueledM_ok (rec prog d k e st)) ==>
  CL_FueledM_ok (CL_nestContNew_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us ds nPc cty st)
Proof
  strip_tac >>
  simp [Once CL_nestContNew_FueledM_def] >>
  fuel_mono_tac [positivity_nestGrowGroup_monotone, positivity_nestFrame_monotone]
QED

Theorem positivity_nestContKey_monotone[local]:
  (!prog d k e st. CL_FueledM_ok (rec prog d k e st)) ==>
  CL_FueledM_ok (CL_nestContKey_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us ds nPc cty st)
Proof
  strip_tac >>
  simp [Once CL_nestContKey_FueledM_def] >>
  fuel_mono_tac [positivity_nestContNew_monotone]
QED

Theorem positivity_nestCont_monotone[local]:
  (!prog d k e st. CL_FueledM_ok (rec prog d k e st)) ==>
  CL_FueledM_ok (CL_nestCont_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us args st)
Proof
  strip_tac >>
  simp [Once CL_nestCont_FueledM_def] >>
  fuel_mono_tac [positivity_nestContKey_monotone, positivity_nestInstType_monotone]
QED

Theorem positivity_nestPos_monotone[local]:
  !fuel prog d k e st. CL_FueledM_ok (CL_nestPos_FueledM (CL_fueledOpsM mode) env ctx fuel prog d k e st)
Proof
  Induct >>
  simp [Once CL_nestPos_FueledM_def] >>
  fuel_mono_tac [positivity_nestCont_monotone]
QED

Theorem positivity_nestRoot_monotone[local]:
  !css st. CL_FueledM_ok (CL_nestRoot_FueledM (CL_fueledOpsM mode) env ctx holes css st)
Proof
  Induct >>
  simp [Once CL_nestRoot_FueledM_def] >>
  fuel_mono_tac [positivity_nestCtors_monotone, positivity_nestPos_monotone]
QED

Theorem positivity_block_ctx_run[local]:
  CL_EnvWF env /\
  (!ms. MEM ms p.members ==> ~CL_Expr_hasFvar ms.cvT.type) /\
  (!cv. MEM cv (CL_BlockShape_formers p) ==> CL_Expr_WScoped 0 cv.type) /\
  CL_Cached_CSOK mode F env s0 /\
  CL_blockNestCtx_CheckCM p (CL_Env_findQ env) s0 = CL_Except_ok ((ctx, holes), s1) ==>
  CL_Cached_CSOK mode F env s1 /\
  CL_Cached_Runs (CL_blockNestCtx_FueledM p (CL_Env_findQ env)) (ctx, holes) /\
  CL_NestCtxOk ctx /\ CL_Cached_HolesOk (CL_NestCtx_hiAt ctx 0) holes /\
  CL_Cached_AllWS (CL_NestCtx_hiAt ctx 0) ctx.params /\ LENGTH ctx.names <= LENGTH holes
Proof
  strip_tac >>
  drule_all_then strip_assume_tac
    (REWRITE_RULE [CL_Triple_CheckCM_run] CL_Cached_blockNestCtxS_spec) >>
  gvs [] >> imp_res_tac CL_nestHoles_length >> simp []
QED

(* Lean: ConLeche.Cached.checkBlockPositivityS_spec  Verify_Cached_NestPosC.lean:724 *)
Theorem CL_Cached_checkBlockPositivityS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(p:CL_BlockShape).
       (!(ms:CL_MemberShape). MEM ms p.members ==> ~CL_Expr_hasFvar ms.cvT.type) ==>
       (!(cv:CL_ConstantVal). MEM cv (CL_BlockShape_formers p) ==> CL_Expr_WScoped 0 cv.type) ==>
       (!(ctorList:(CL_ConstantVal # num) list).
          MEM ctorList (CL_BlockShape_memberCtors p) ==>
          (!(c:CL_ConstantVal # num). MEM c ctorList ==> CL_Expr_WScoped 0 (FST c).type)) ==>
       (!(s0:CL_Cached_CState).
          CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
          CL_Triple_CheckCM
            (CL_checkBlockPositivity_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env
               (CL_Env_findQ env)
               p)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:(CL_NestFieldKind list # CL_Expr) list list # CL_NestState) (s':CL_Cached_CState).
               CL_Cached_CSOK CL_CheckMode_verified F env s' /\
               CL_Cached_Runs
                 (CL_checkBlockPositivity_FueledM (CL_fueledOpsM CL_CheckMode_verified) env
                    (CL_Env_findQ env)
                    p)
                 v)))
Proof
  simp [CL_Triple_CheckCM_run, CL_checkBlockPositivity_CheckCM_def,
        CL_StateT_bind_ok, CL_StateT_pure_apply, pairTheory.EXISTS_PROD] >>
  rpt strip_tac >> gvs [] >>
  drule_all_then strip_assume_tac positivity_block_ctx_run >>
  drule_all_then (strip_assume_tac o BETA_RULE)
    (REWRITE_RULE [CL_Triple_CheckCM_run] CL_Cached_nestUniformS_spec) >>
  `CL_Cached_ListAll (CL_Cached_ListAll CL_Cached_CtorClosed) (CL_BlockShape_memberCtors p)` by
    (irule CL_Cached_ctorsClosed >> first_assum ACCEPT_TAC) >>
  drule_all_then (strip_assume_tac o BETA_RULE)
    (REWRITE_RULE [CL_Triple_CheckCM_run] CL_Cached_nestRootS_spec) >>
  fs [] >>
  drule_all_then (strip_assume_tac o BETA_RULE)
    (REWRITE_RULE [CL_Triple_CheckCM_run] CL_Cached_checkAbsCtorSortsAllS_spec) >>
  asm_simp_tac (srw_ss()) [CL_checkBlockPositivity_FueledM_def] >>
  irule CL_Cached_Runs_bind >>
  simp [positivity_ctx_monotone, positivity_uniform_monotone, positivity_nestRoot_monotone,
        positivity_all_sorts_monotone, CL_FueledM_ok_bind, CL_FueledM_ok_pure,
        pairTheory.ELIM_UNCURRY] >>
  first_assum (irule_at Any) >> simp [] >>
  irule CL_Cached_Runs_bind >>
  simp [positivity_uniform_monotone, positivity_nestRoot_monotone,
        positivity_all_sorts_monotone, CL_FueledM_ok_bind, CL_FueledM_ok_pure,
        pairTheory.ELIM_UNCURRY] >>
  irule CL_Cached_Runs_bind >>
  simp [positivity_nestRoot_monotone, positivity_all_sorts_monotone,
        CL_FueledM_ok_bind, CL_FueledM_ok_pure, pairTheory.ELIM_UNCURRY] >>
  first_assum (irule_at Any) >> simp [] >>
  irule CL_Cached_Runs_bind >>
  simp [positivity_all_sorts_monotone, CL_FueledM_ok_pure, CL_Cached_Runs_pure] >>
  TRY (first_assum (irule_at Any)) >> simp []
QED
