Theory CL3_Verify_Cached_NestPosC_22
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT3_Cached_CheckerC CLT_Kernel_Env CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT3_Cached_StateC
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3
  CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7
  CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11
  CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15
  CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19
  CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2
  CL3_Verify_Cached_NestPosC_3 CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5
  CL3_Verify_Cached_NestPosC_6 CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8
  CL3_Verify_Cached_NestPosC_9 CL3_Verify_Cached_NestPosC_10 CL3_Verify_Cached_NestPosC_11
  CL3_Verify_Cached_NestPosC_12 CL3_Verify_Cached_NestPosC_13 CL3_Verify_Cached_NestPosC_14
  CL3_Verify_Cached_NestPosC_15 CL3_Verify_Cached_NestPosC_16 CL3_Verify_Cached_NestPosC_17
  CL3_Verify_Cached_NestPosC_18 CL3_Verify_Cached_NestPosC_19 CL3_Verify_Cached_NestPosC_20
  CL3_Verify_Cached_NestPosC_21 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem nest_fueled_ops_ok[local]:
  (!mode env d e. CL_FueledM_ok ((CL_fueledOpsM mode).whnf env d e)) /\
  (!mode env d e. CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e)) /\
  (!mode env d e. CL_FueledM_ok ((CL_fueledOpsM mode).ensureSort env d e)) /\
  (!mode env d a b. CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d a b))
Proof
  simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
  metis_tac [CL_whnf_mono, CL_inferTypeCore_mono, CL_ensureSortCore_mono, CL_isDefEqCore_mono]
QED

Theorem nest_fueled_option_ok[local]:
  (!oopt err. CL_FueledM_ok (CL_unwrapOr_FueledM oopt err)) /\
  (!msg oopt. CL_FueledM_ok (CL_liftFueled_FueledM msg oopt))
Proof
  conj_tac >> Cases_on `oopt` >>
  simp [CL_unwrapOr_FueledM_def, CL_liftFueled_FueledM_def,
        CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem nest_runs_bind[local]:
  CL_FueledM_ok x /\ (!a. CL_FueledM_ok (f a)) /\
  (?a. CL_Cached_Runs x a /\ CL_Cached_Runs (f a) b) ==>
  CL_Cached_Runs (CL_FueledM_bind x f) b
Proof
  metis_tac [CL_Cached_Runs_bind]
QED

fun nest_ok_tac deps =
  let val lemmas = nest_fueled_ops_ok :: nest_fueled_option_ok ::
                   CL_FueledM_ok_pure :: CL_FueledM_ok_throw :: deps
  in rpt (FIRST [(simp lemmas >> NO_TAC),
                 FIRST_ASSUM MATCH_ACCEPT_TAC,
                 CHANGED_TAC (simp [LET_THM, FORALL_PROD]),
                 gen_tac, conj_tac, irule CL_FueledM_ok_bind,
                 FIRST (map irule deps), CHANGED_TAC (FIRST_ASSUM MATCH_MP_TAC),
                 BasicProvers.TOP_CASE_TAC, IF_CASES_TAC] >> TRY (simp []))
  end;

Theorem whnfTelescope_fuel_ok[local]:
  !fuel mode env i e.
  CL_FueledM_ok (CL_whnfTelescope_FueledM (CL_fueledOpsM mode) env i fuel e)
Proof
  Induct_on `fuel` >> rpt strip_tac >> 
  simp [Once CL_whnfTelescope_FueledM_def] >>
  nest_ok_tac []
QED

Theorem reducedFormer_fuel_ok[local]:
  
  CL_FueledM_ok (CL_reducedFormer_FueledM (CL_fueledOpsM mode) env cv n)
Proof
  rpt strip_tac >> 
  simp [Once CL_reducedFormer_FueledM_def] >>
  nest_ok_tac [whnfTelescope_fuel_ok]
QED

Theorem familyTelescope_fuel_ok[local]:
  
  CL_FueledM_ok (CL_familyTelescope_FueledM (CL_fueledOpsM mode) env cv caps)
Proof
  rpt strip_tac >> 
  simp [Once CL_familyTelescope_FueledM_def] >>
  nest_ok_tac [whnfTelescope_fuel_ok, reducedFormer_fuel_ok]
QED

Theorem checkSpineAt_fuel_ok[local]:
  !ass mode env d t.
  CL_FueledM_ok (CL_checkSpineAt_FueledM (CL_fueledOpsM mode) env d t ass)
Proof
  Induct_on `ass` >> rpt strip_tac >> 
  simp [Once CL_checkSpineAt_FueledM_def] >>
  nest_ok_tac [whnfTelescope_fuel_ok, reducedFormer_fuel_ok, familyTelescope_fuel_ok]
QED

Theorem familyKeyCheck_fuel_ok[local]:
  
  CL_FueledM_ok (CL_familyKeyCheck_FueledM (CL_fueledOpsM mode) env findQ d c us ds)
Proof
  rpt strip_tac >> 
  simp [Once CL_familyKeyCheck_FueledM_def] >>
  nest_ok_tac [whnfTelescope_fuel_ok, reducedFormer_fuel_ok, familyTelescope_fuel_ok, checkSpineAt_fuel_ok]
QED

Theorem familyKeyChecks_fuel_ok[local]:
  !cs mode env findQ d us ds.
  CL_FueledM_ok (CL_familyKeyChecks_FueledM (CL_fueledOpsM mode) env findQ d us ds cs)
Proof
  Induct_on `cs` >> rpt strip_tac >> 
  simp [Once CL_familyKeyChecks_FueledM_def] >>
  nest_ok_tac [whnfTelescope_fuel_ok, reducedFormer_fuel_ok, familyTelescope_fuel_ok, checkSpineAt_fuel_ok, familyKeyCheck_fuel_ok]
QED

Theorem nestInstType_fuel_ok[local]:
  
  CL_FueledM_ok (CL_nestInstType_FueledM ctx (CL_fueledOpsM mode) env hi key)
Proof
  rpt strip_tac >> 
  simp [Once CL_nestInstType_FueledM_def] >>
  nest_ok_tac [whnfTelescope_fuel_ok, reducedFormer_fuel_ok, familyTelescope_fuel_ok, checkSpineAt_fuel_ok, familyKeyCheck_fuel_ok, familyKeyChecks_fuel_ok]
QED

Theorem nestFields_fuel_ok[local]:
  !nF rec prog base err j cur st. (!prog dep kb e st. CL_FueledM_ok (rec prog dep kb e st)) ==>
  CL_FueledM_ok (CL_nestFields_FueledM rec prog base err nF j cur st)
Proof
  Induct_on `nF` >> rpt strip_tac >> 
  simp [Once CL_nestFields_FueledM_def] >>
  nest_ok_tac [whnfTelescope_fuel_ok, reducedFormer_fuel_ok, familyTelescope_fuel_ok, checkSpineAt_fuel_ok, familyKeyCheck_fuel_ok, familyKeyChecks_fuel_ok, nestInstType_fuel_ok]
QED

Theorem nestCtors_fuel_ok[local]:
  !cs ctx mode env rec prog hi us ds names holes st. (!w prog dep kb e st. CL_FueledM_ok (rec w prog dep kb e st)) ==>
  CL_FueledM_ok (CL_nestCtors_FueledM ctx (CL_fueledOpsM mode) env rec prog hi us ds names holes cs st)
Proof
  Induct_on `cs` >> rpt strip_tac >> TRY (PairCases_on `h`) >> 
  simp [Once CL_nestCtors_FueledM_def] >>
  nest_ok_tac [whnfTelescope_fuel_ok, reducedFormer_fuel_ok, familyTelescope_fuel_ok, checkSpineAt_fuel_ok, familyKeyCheck_fuel_ok, familyKeyChecks_fuel_ok, nestInstType_fuel_ok, nestFields_fuel_ok]
QED

Theorem nestGrowGroup_fuel_ok[local]:
  !cs ctx mode env hi us ds grp.
  CL_FueledM_ok (CL_nestGrowGroup_FueledM ctx (CL_fueledOpsM mode) env hi us ds cs grp)
Proof
  Induct_on `cs` >> rpt strip_tac >> 
  simp [Once CL_nestGrowGroup_FueledM_def] >>
  nest_ok_tac [whnfTelescope_fuel_ok, reducedFormer_fuel_ok, familyTelescope_fuel_ok, checkSpineAt_fuel_ok, familyKeyCheck_fuel_ok, familyKeyChecks_fuel_ok, nestInstType_fuel_ok, nestFields_fuel_ok, nestCtors_fuel_ok]
QED

Theorem nestGroupCtors_fuel_ok[local]:
  !cs ctx nPc.
  CL_FueledM_ok (CL_nestGroupCtors_FueledM ctx nPc cs)
Proof
  Induct_on `cs` >> rpt strip_tac >> 
  simp [Once CL_nestGroupCtors_FueledM_def] >>
  nest_ok_tac [whnfTelescope_fuel_ok, reducedFormer_fuel_ok, familyTelescope_fuel_ok, checkSpineAt_fuel_ok, familyKeyCheck_fuel_ok, familyKeyChecks_fuel_ok, nestInstType_fuel_ok, nestFields_fuel_ok, nestCtors_fuel_ok, nestGrowGroup_fuel_ok]
QED

Theorem nestFrame_fuel_ok[local]:
  !ctx mode env rec prog hi us ds nPc grp st. (!prog dep kb e st. CL_FueledM_ok (rec prog dep kb e st)) ==>
  CL_FueledM_ok (CL_nestFrame_FueledM ctx (CL_fueledOpsM mode) env rec prog hi us ds nPc grp st)
Proof
  rpt strip_tac >> 
  simp [Once CL_nestFrame_FueledM_def] >>
  nest_ok_tac [whnfTelescope_fuel_ok, reducedFormer_fuel_ok, familyTelescope_fuel_ok, checkSpineAt_fuel_ok, familyKeyCheck_fuel_ok, familyKeyChecks_fuel_ok, nestInstType_fuel_ok, nestFields_fuel_ok, nestCtors_fuel_ok, nestGrowGroup_fuel_ok, nestGroupCtors_fuel_ok]
QED

Theorem nestContNew_fuel_ok[local]:
  !ctx mode env rec prog kb n us ds nPc cty st. (!prog dep kb e st. CL_FueledM_ok (rec prog dep kb e st)) ==>
  CL_FueledM_ok (CL_nestContNew_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us ds nPc cty st)
Proof
  rpt strip_tac >> 
  simp [Once CL_nestContNew_FueledM_def] >>
  nest_ok_tac [whnfTelescope_fuel_ok, reducedFormer_fuel_ok, familyTelescope_fuel_ok, checkSpineAt_fuel_ok, familyKeyCheck_fuel_ok, familyKeyChecks_fuel_ok, nestInstType_fuel_ok, nestFields_fuel_ok, nestCtors_fuel_ok, nestGrowGroup_fuel_ok, nestGroupCtors_fuel_ok, nestFrame_fuel_ok]
QED

Theorem nestContKey_fuel_ok[local]:
  !ctx mode env rec prog kb n us ds nPc cty st. (!prog dep kb e st. CL_FueledM_ok (rec prog dep kb e st)) ==>
  CL_FueledM_ok (CL_nestContKey_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us ds nPc cty st)
Proof
  rpt strip_tac >> 
  simp [Once CL_nestContKey_FueledM_def] >>
  nest_ok_tac [whnfTelescope_fuel_ok, reducedFormer_fuel_ok, familyTelescope_fuel_ok, checkSpineAt_fuel_ok, familyKeyCheck_fuel_ok, familyKeyChecks_fuel_ok, nestInstType_fuel_ok, nestFields_fuel_ok, nestCtors_fuel_ok, nestGrowGroup_fuel_ok, nestGroupCtors_fuel_ok, nestFrame_fuel_ok, nestContNew_fuel_ok]
QED

Theorem nestCont_fuel_ok[local]:
  !ctx mode env rec prog kb n us args st. (!prog dep kb e st. CL_FueledM_ok (rec prog dep kb e st)) ==>
  CL_FueledM_ok (CL_nestCont_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us args st)
Proof
  rpt strip_tac >> 
  simp [Once CL_nestCont_FueledM_def] >>
  nest_ok_tac [whnfTelescope_fuel_ok, reducedFormer_fuel_ok, familyTelescope_fuel_ok, checkSpineAt_fuel_ok, familyKeyCheck_fuel_ok, familyKeyChecks_fuel_ok, nestInstType_fuel_ok, nestFields_fuel_ok, nestCtors_fuel_ok, nestGrowGroup_fuel_ok, nestGroupCtors_fuel_ok, nestFrame_fuel_ok, nestContNew_fuel_ok, nestContKey_fuel_ok]
QED

Theorem nestPos_fuel_ok[local]:
  !fuel mode env ctx prog dep kb e st.
  CL_FueledM_ok (CL_nestPos_FueledM (CL_fueledOpsM mode) env ctx fuel prog dep kb e st)
Proof
  Induct_on `fuel` >> rpt strip_tac >> 
  simp [Once CL_nestPos_FueledM_def] >>
  nest_ok_tac [whnfTelescope_fuel_ok, reducedFormer_fuel_ok, familyTelescope_fuel_ok, checkSpineAt_fuel_ok, familyKeyCheck_fuel_ok, familyKeyChecks_fuel_ok, nestInstType_fuel_ok, nestFields_fuel_ok, nestCtors_fuel_ok, nestGrowGroup_fuel_ok, nestGroupCtors_fuel_ok, nestFrame_fuel_ok, nestContNew_fuel_ok, nestContKey_fuel_ok, nestCont_fuel_ok]
QED

Theorem nestSeeds_fuel_ok[local]:
  !ks mode env ctx st.
  CL_FueledM_ok (CL_nestSeeds_FueledM (CL_fueledOpsM mode) env ctx ks st)
Proof
  Induct_on `ks` >> rpt strip_tac >> TRY (PairCases_on `h`) >> 
  simp [Once CL_nestSeeds_FueledM_def] >>
  nest_ok_tac [whnfTelescope_fuel_ok, reducedFormer_fuel_ok, familyTelescope_fuel_ok, checkSpineAt_fuel_ok, familyKeyCheck_fuel_ok, familyKeyChecks_fuel_ok, nestInstType_fuel_ok, nestFields_fuel_ok, nestCtors_fuel_ok, nestGrowGroup_fuel_ok, nestGroupCtors_fuel_ok, nestFrame_fuel_ok, nestContNew_fuel_ok, nestContKey_fuel_ok, nestCont_fuel_ok, nestPos_fuel_ok]
QED

(* Lean: ConLeche.Cached.nestSeedsS_spec  Verify_Cached_NestPosC.lean:651 *)
Theorem CL_Cached_nestSeedsS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(ctx:CL_NestCtx).
       CL_NestCtxOk ctx ==>
       (!(ks:(CL_NestKey # num) list) (st:CL_NestState) (s0:CL_Cached_CState).
          CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
          CL_Cached_ListAll (CL_Cached_SeedWS (CL_NestCtx_hiAt ctx 0)) ks ==>
          CL_Triple_CheckCM
            (CL_nestSeeds_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env ctx ks st)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:CL_NestState) (s':CL_Cached_CState).
               CL_Cached_CSOK CL_CheckMode_verified F env s' /\
               CL_Cached_Runs (CL_nestSeeds_FueledM (CL_fueledOpsM CL_CheckMode_verified) env ctx ks st) v)))
Proof
  simp [CL_Triple_CheckCM_run] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Induct_on `ks` >-
    simp [Once CL_nestSeeds_CheckCM_def, Once CL_nestSeeds_FueledM_def,
          CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  rpt gen_tac >>
  PairCases_on `h` >>
  simp [Once CL_nestSeeds_CheckCM_def, Once CL_nestSeeds_FueledM_def,
        CL_Cached_ListAll_cons_eq,
        CL_Cached_SeedWS_eq, LET_THM, CL_StateT_bind_ok, EXISTS_PROD] >>
  rpt strip_tac >>
  rename1 `CL_nestInstType_CheckCM _ _ _ _ _ s0 = CL_Except_ok ((np,cty),si)` >>
  rename1 `CL_nestContKey_CheckCM _ _ _ _ _ _ _ _ _ _ _ _ si = CL_Except_ok ((kind,st1),sj)` >>
  rename1 `CL_nestSeeds_CheckCM _ _ _ ks st1 sj = CL_Except_ok (v,sf)` >>
  `CL_Cached_CSOK CL_CheckMode_verified F env si /\
   CL_Cached_Runs (CL_nestInstType_FueledM ctx (CL_fueledOpsM CL_CheckMode_verified)
     env (CL_NestCtx_hiAt ctx 0) h0) (np,cty) /\
   CL_Cached_InstWS h0.ds cty` by
    (mp_tac (Q.SPEC `env` CL_Cached_nestInstTypeS_spec) >>
     simp [] >> disch_then (qspec_then `ctx` mp_tac) >> simp [] >>
     disch_then (qspec_then `s0` mp_tac) >> simp [] >>
     disch_then (qspecl_then [`CL_NestCtx_hiAt ctx 0`, `h0`] mp_tac) >>
     simp [CL_Triple_CheckCM_run] >>
     disch_then (qspecl_then [`(np,cty)`, `si`] mp_tac) >> simp []) >>
  qabbrev_tac `fuel = FOLDL (\a d. MAX a (CL_whnfWalkFuel d)) CL_fuelSlack h0.ds` >>
  (* Apply the container specification, then the induction hypothesis. *)
  `CL_Cached_RecSpec CL_CheckMode_verified env
     (CL_nestPos_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env ctx fuel)
     (CL_nestPos_FueledM (CL_fueledOpsM CL_CheckMode_verified) env ctx fuel)` by
    metis_tac [CL_Cached_nestPosS_spec] >>
  `CL_Cached_CSOK CL_CheckMode_verified F env sj /\
   CL_Cached_Runs (CL_nestContKey_FueledM ctx (CL_fueledOpsM CL_CheckMode_verified) env
     (CL_nestPos_FueledM (CL_fueledOpsM CL_CheckMode_verified) env ctx fuel)
     [] 0 h0.cname h0.lvls h0.ds h1 cty st) (kind,st1)` by
    (mp_tac (Q.SPECL [`env`,
         `CL_nestPos_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env ctx fuel`,
         `CL_nestPos_FueledM (CL_fueledOpsM CL_CheckMode_verified) env ctx fuel`]
        CL_Cached_nestContKeyS_spec) >>
     simp [nestPos_fuel_ok] >>
     disch_then (qspec_then `ctx` mp_tac) >> simp [] >>
     disch_then (qspecl_then [`[]`,`0`,`h0.cname`,`h0.lvls`,`h0.ds`,`h1`] mp_tac) >>
     simp [] >> disch_then (qspec_then `cty` mp_tac) >> simp [] >>
     disch_then (qspecl_then [`st`,`si`] mp_tac) >> simp [CL_Triple_CheckCM_run] >>
     disch_then (qspecl_then [`(kind,st1)`, `sj`] mp_tac) >> simp []) >>
  `CL_Cached_CSOK CL_CheckMode_verified F env sf /\
   CL_Cached_Runs (CL_nestSeeds_FueledM (CL_fueledOpsM CL_CheckMode_verified) env ctx ks st1) v`
    by (qpat_x_assum `!st0 s. _` (qspecl_then [`st1`,`sj`] mp_tac) >>
        simp [] >> disch_then (qspecl_then [`v`,`sf`] mp_tac) >> simp []) >>
  simp [] >>
  irule nest_runs_bind >>
  simp [FORALL_PROD, nestInstType_fuel_ok, nestContKey_fuel_ok, nestPos_fuel_ok,
        nestSeeds_fuel_ok, CL_FueledM_ok_bind] >>
  qexists_tac `(np,cty)` >> simp [LET_THM] >>
  irule nest_runs_bind >>
  simp [FORALL_PROD, nestContKey_fuel_ok, nestPos_fuel_ok, nestSeeds_fuel_ok] >>
  qexists_tac `(kind,st1)` >> simp [LET_THM]
QED
