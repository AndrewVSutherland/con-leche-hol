Theory CL3_Verify_Cached_NestPosC_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT_Kernel_Basis_Names CLT3_Cached_CheckerC CLT_Kernel_Env CLT3_Kernel_CheckerBase
  CLT3_Kernel_ExprOps CLT_Verify_EnvWF CL_Kernel_Name_1 CLT_Kernel_ExprOps CLT3_Cached_StateC CLT_Verify_Shift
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
  CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_DiscC4_1 CL3_Verify_Cached_DiscC4_2 CL3_Verify_Cached_DiscC4_3
  CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6 CL3_Verify_Cached_DiscC4_7 CL3_Verify_Cached_DiscC4_9
  CL3_Verify_Cached_DiscC4_10 CL3_Verify_Cached_DiscC4_11 CL3_Verify_Cached_DiscC4_12
  CL3_Verify_Cached_DiscC4_13 CL3_Verify_Cached_DiscC4_14 CL3_Verify_Cached_DiscC4_15
  CL3_Verify_Cached_DiscC4_16 CL3_Verify_Cached_DiscC4_17 CL3_Verify_Cached_DiscC4_18
  CL3_Verify_Cached_DiscC4_19 CL3_Verify_Cached_DiscC4_20 CL3_Verify_Cached_DiscC4_21
  CL3_Verify_Cached_DiscC4_22 CL3_Verify_Cached_DiscC4_23 CL3_Verify_Cached_DiscC4_24
  CL3_Verify_Cached_DiscC4_25 CL3_Verify_Cached_DiscC4_26 CL3_Verify_Cached_DiscC4_27 CL3_Verify_Cached_SimCS_1
  CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2 CL3_Verify_Cached_NestPosC_3
  CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5 CL3_Verify_Cached_NestPosC_6
  CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8 CL3_Verify_Cached_NestPosC_9
  CL3_Verify_Cached_NestPosC_10 CL3_Verify_Cached_NestPosC_11 CL3_Verify_Cached_NestPosC_12
  CL3_Verify_Cached_NestPosC_13 CL3_Verify_Mono_3 CL_Verify_Abstract_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem nest14_fueled_whnf_ok[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).whnf env d e)
Proof
  simp [CL_FueledM_ok_def, CL_fueledOpsM_def] >> metis_tac [CL_whnf_mono]
QED

Theorem nest14_unwrap_ok[local]:
  CL_FueledM_ok (CL_unwrapOr_FueledM opt err)
Proof
  Cases_on `opt` >> simp [CL_unwrapOr_FueledM_def, CL_FueledM_ok_throw, CL_FueledM_ok_pure]
QED

Theorem nest14_lift_ok[local]:
  CL_FueledM_ok (CL_liftFueled_FueledM what opt)
Proof
  Cases_on `opt` >> simp [CL_liftFueled_FueledM_def, CL_FueledM_ok_throw, CL_FueledM_ok_pure]
QED

val nest14_ok_base =
  [CL_FueledM_ok_pure, CL_FueledM_ok_throw, nest14_unwrap_ok,
   nest14_lift_ok, nest14_fueled_whnf_ok, LET_THM, pairTheory.UNCURRY];
fun nest14_ok_tac ths =
  rpt (CHANGED_TAC (simp (ths @ nest14_ok_base)) ORELSE
       (match_mp_tac CL_FueledM_ok_bind >> conj_tac) ORELSE
       gen_tac ORELSE COND_CASES_TAC ORELSE BasicProvers.TOP_CASE_TAC);

Theorem nest14_whnfTelescope_ok[local]:
  !n i e. CL_FueledM_ok (CL_whnfTelescope_FueledM (CL_fueledOpsM mode) env i n e)
Proof
  Induct >> rpt gen_tac >> PURE_ONCE_REWRITE_TAC [CL_whnfTelescope_FueledM_def] >>
  nest14_ok_tac []
QED

Theorem nest14_nestInstType_ok[local]:
  CL_FueledM_ok (CL_nestInstType_FueledM ctx (CL_fueledOpsM mode) env hi key)
Proof
  simp [CL_nestInstType_FueledM_def, CL_familyTelescope_FueledM_def, CL_reducedFormer_FueledM_def] >>
  nest14_ok_tac [nest14_whnfTelescope_ok]
QED

Theorem nest14_fueled_infer_ok[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e)
Proof
  simp [CL_FueledM_ok_def, CL_fueledOpsM_def] >> metis_tac [CL_inferTypeCore_mono]
QED

Theorem nest14_fueled_sort_ok[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).ensureSort env d e)
Proof
  simp [CL_FueledM_ok_def, CL_fueledOpsM_def] >> metis_tac [CL_ensureSortCore_mono]
QED

Theorem nest14_fueled_defeq_ok[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d a b)
Proof
  simp [CL_FueledM_ok_def, CL_fueledOpsM_def] >> metis_tac [CL_isDefEqCore_mono]
QED

Theorem nest14_checkSpineAt_ok[local]:
  !ds ty. CL_FueledM_ok (CL_checkSpineAt_FueledM (CL_fueledOpsM mode) env d ty ds)
Proof
  Induct >> rpt gen_tac >> PURE_ONCE_REWRITE_TAC [CL_checkSpineAt_FueledM_def] >>
  nest14_ok_tac [nest14_fueled_infer_ok, nest14_fueled_defeq_ok]
QED

Theorem nest14_familyKeyChecks_ok[local]:
  !cs. CL_FueledM_ok (CL_familyKeyChecks_FueledM (CL_fueledOpsM mode) env findQ d us ds cs)
Proof
  Induct >> rpt gen_tac >> PURE_ONCE_REWRITE_TAC [CL_familyKeyChecks_FueledM_def] >>
  nest14_ok_tac [CL_familyKeyCheck_FueledM_def, CL_familyTelescope_FueledM_def,
    CL_reducedFormer_FueledM_def, nest14_whnfTelescope_ok, nest14_checkSpineAt_ok]
QED

Theorem nest14_nestGroupCtors_ok[local]:
  !cs. CL_FueledM_ok (CL_nestGroupCtors_FueledM ctx nPc cs)
Proof
  Induct >> rpt gen_tac >> PURE_ONCE_REWRITE_TAC [CL_nestGroupCtors_FueledM_def] >> nest14_ok_tac []
QED

Theorem nest14_nestGrowGroup_ok[local]:
  !cs grp. CL_FueledM_ok (CL_nestGrowGroup_FueledM ctx (CL_fueledOpsM mode) env hi us ds cs grp)
Proof
  Induct >> rpt gen_tac >> PURE_ONCE_REWRITE_TAC [CL_nestGrowGroup_FueledM_def] >>
  nest14_ok_tac [nest14_nestInstType_ok]
QED

Theorem nest14_nestFields_ok[local]:
  (!p d k e s. CL_FueledM_ok (rec p d k e s)) ==>
  !n j cur st. CL_FueledM_ok (CL_nestFields_FueledM rec prog base err n j cur st)
Proof
  strip_tac >> Induct >> rpt gen_tac >> PURE_ONCE_REWRITE_TAC [CL_nestFields_FueledM_def] >>
  nest14_ok_tac []
QED

Theorem nest14_nestCtors_ok[local]:
  (!x p d k e s. CL_FueledM_ok (rec x p d k e s)) ==>
  !cs st. CL_FueledM_ok (CL_nestCtors_FueledM ctx (CL_fueledOpsM mode) env rec prog hi us ds names holes cs st)
Proof
  strip_tac >> Induct >> rpt gen_tac >> TRY (Cases_on `h`) >>
  PURE_ONCE_REWRITE_TAC [CL_nestCtors_FueledM_def] >>
  nest14_ok_tac [nest14_nestFields_ok, nest14_fueled_infer_ok, nest14_fueled_sort_ok]
QED

Theorem nest14_nestContKey_ok[local]:
  (!p d k e s. CL_FueledM_ok (rec p d k e s)) ==>
  CL_FueledM_ok (CL_nestContKey_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us ds nPc cty st)
Proof
  strip_tac >> nest14_ok_tac [CL_nestContKey_FueledM_def, CL_nestContNew_FueledM_def,
    CL_nestFrame_FueledM_def, nest14_nestGrowGroup_ok, nest14_familyKeyChecks_ok,
    nest14_nestGroupCtors_ok, nest14_nestCtors_ok]
QED

Theorem nest14_nestCont_ok[local]:
  (!p d k e s. CL_FueledM_ok (rec p d k e s)) ==>
  CL_FueledM_ok (CL_nestCont_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us args st)
Proof
  strip_tac >> nest14_ok_tac [CL_nestCont_FueledM_def, nest14_nestInstType_ok, nest14_nestContKey_ok]
QED

Theorem nest14_nestPos_ok[local]:
  !fuel prog dep kb e st. CL_FueledM_ok (CL_nestPos_FueledM (CL_fueledOpsM mode) env ctx fuel prog dep kb e st)
Proof
  Induct >> rpt gen_tac >> PURE_ONCE_REWRITE_TAC [CL_nestPos_FueledM_def] >>
  nest14_ok_tac [nest14_nestCont_ok]
QED

Theorem nest14_MAX_bounds[local]:
  k <= MAX k j /\ j <= MAX k j
Proof
  rw [arithmeticTheory.MAX_DEF] >> decide_tac
QED

Theorem nest14_runs_bind[local]:
  !a. CL_FueledM_ok x /\ CL_FueledM_ok (f a) /\ CL_Cached_Runs x a /\ CL_Cached_Runs (f a) b ==>
  CL_Cached_Runs (CL_FueledM_bind x f) b
Proof
  rw [CL_Cached_Runs_def, CL_FueledM_ok_def, CL_FueledM_bind_def, CL_Except_bind_ok] >>
  rename1 `x k = CL_Except_ok a` >> rename1 `f a j = CL_Except_ok b` >>
  qexists_tac `MAX k j` >> qexists_tac `a` >>
  metis_tac [nest14_MAX_bounds]
QED

Theorem nest14_fueled_pure_bind[local]:
  CL_FueledM_bind (CL_FueledM_pure a) f = f a
Proof
  simp [FUN_EQ_THM, CL_FueledM_bind_def, CL_FueledM_pure_def, CL_Except_bind_def]
QED

(* Lean: ConLeche.Cached.nestContS_spec  Verify_Cached_NestPosC.lean:471 *)
Theorem CL_Cached_nestContS_spec:
  !(env:CL_Env) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) (rec':CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    (!(a0:CL_NestHole list) (a1:num) (a2:num) (a3:CL_Expr) (a4:CL_NestState).
       CL_FueledM_ok (rec' a0 a1 a2 a3 a4)) ==>
    CL_EnvWF env ==>
    (!(ctx:CL_NestCtx).
       CL_NestCtxOk ctx ==>
       CL_Cached_RecSpec CL_CheckMode_verified env rec rec' ==>
       (!(prog:CL_NestHole list) (kb:num) (n:CL_Name) (us:CL_Level list) (args:CL_Expr list) (dep:num).
          CL_Cached_AllWS dep args ==>
          (!(st:CL_NestState) (s0:CL_Cached_CState).
             CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
             CL_Triple_CheckCM
               (CL_nestCont_CheckCM ctx (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env rec
                  prog
                  kb
                  n
                  us
                  args
                  st)
               (\(s:CL_Cached_CState). s = s0)
               (\(v:CL_NestFieldKind # CL_NestState) (s':CL_Cached_CState).
                  CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                  CL_Cached_Runs
                    (CL_nestCont_FueledM ctx (CL_fueledOpsM CL_CheckMode_verified) env rec' prog kb n us args
                       st)
                    v))))
Proof
  PURE_REWRITE_TAC [CL_Triple_CheckCM_run] >> rpt (gen_tac ORELSE disch_tac) >>
  Cases_on `CL_nestContainer ctx n` >>
  gvs [CL_nestCont_CheckCM_def, CL_unwrapOr_def, CL_StateT_bind_ok,
    CL_StateT_pure_apply, CL_StateT_throw_apply, CL_StateT_if_apply, LET_THM, AllCaseEqs(), combinTheory.o_DEF] >>
  rename1 `CL_nestContainer ctx n = SOME q` >>
  rename1 `CL_nestInstType_CheckCM _ _ _ _ _ s0 = CL_Except_ok (ni,s1)` >>
  `CL_Cached_CSOK CL_CheckMode_verified F env s1 /\
   CL_Cached_Runs
     (CL_nestInstType_FueledM ctx (CL_fueledOpsM CL_CheckMode_verified) env
        (CL_NestCtx_hiAt ctx (LENGTH prog))
        (<| cname := n; lvls := us; ds := TAKE (FST q) args |>)) ni /\
   CL_Cached_InstWS (TAKE (FST q) args) (SND ni)` by
    (mp_tac (Q.SPEC `env` CL_Cached_nestInstTypeS_spec) >> simp [] >>
     disch_then (qspecl_then [`ctx`] mp_tac) >> simp [] >>
     disch_then (qspecl_then [`s0`] mp_tac) >> simp [] >>
     disch_then (qspecl_then [`CL_NestCtx_hiAt ctx (LENGTH prog)`,
       `<| cname := n; lvls := us; ds := TAKE (FST q) args |>`] mp_tac) >>
     simp [CL_Triple_CheckCM_run] >> disch_then drule >> simp []) >>
  `CL_Cached_AllWS (CL_NestCtx_hiAt ctx (LENGTH prog)) (TAKE (FST q) args)` by
    metis_tac [CL_Cached_allWS_take_guard] >>
  `CL_Cached_CSOK CL_CheckMode_verified F env s' /\
   CL_Cached_Runs
     (CL_nestContKey_FueledM ctx (CL_fueledOpsM CL_CheckMode_verified) env rec' prog kb n us
        (TAKE (FST q) args) (FST q) (SND ni) st) v` by
    (mp_tac (Q.SPECL [`env`, `rec`, `rec'`] CL_Cached_nestContKeyS_spec) >> simp [] >>
     disch_then (qspec_then `ctx` mp_tac) >> simp [] >>
     disch_then (qspecl_then [`prog`, `kb`, `n`, `us`, `TAKE (FST q) args`, `FST q`] mp_tac) >>
     simp [] >> disch_then (qspec_then `SND ni` mp_tac) >> simp [] >>
     disch_then (qspecl_then [`st`, `s1`] mp_tac) >>
     simp [CL_Triple_CheckCM_run] >> disch_then drule >> simp []) >>
  `~(FST ni + FST q < FST q)` by decide_tac >>
  `~EXISTS (\x. CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) x)
    (DROP (FST q) args)` by fs [EVERY_MEM, EXISTS_MEM] >>
  simp [CL_nestCont_FueledM_def, CL_unwrapOr_FueledM_def,
    nest14_fueled_pure_bind, LET_THM, combinTheory.o_DEF] >>
  match_mp_tac (Q.ISPEC `ni : num # CL_Expr` nest14_runs_bind) >>
  simp [nest14_nestInstType_ok, nest14_nestContKey_ok, arithmeticTheory.ADD_COMM]
QED

Theorem nest14_run_post_bind[local]:
  !a. CL_FueledM_ok x /\ CL_Cached_Runs x a /\ CL_FueledM_ok (f a) /\
  (P /\ CL_Cached_Runs (f a) b /\ Q) ==>
  P /\ CL_Cached_Runs (CL_FueledM_bind x f) b /\ Q
Proof
  metis_tac [nest14_runs_bind]
QED

(* Lean: ConLeche.Cached.nestPosS_spec  Verify_Cached_NestPosC.lean:491 *)
Theorem CL_Cached_nestPosS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(ctx:CL_NestCtx).
       CL_NestCtxOk ctx ==>
       (!(fuel:num).
          CL_Cached_RecSpec CL_CheckMode_verified env
            (CL_nestPos_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env ctx fuel)
            (CL_nestPos_FueledM (CL_fueledOpsM CL_CheckMode_verified) env ctx fuel)))
Proof
  rpt (gen_tac ORELSE disch_tac) >> Induct_on `fuel`
  >- simp [CL_Cached_RecSpec_def, CL_Triple_CheckCM_run,
           CL_nestPos_CheckCM_def, CL_StateT_throw_apply] >>
  fs [CL_Cached_RecSpec_def, CL_Triple_CheckCM_run] >>
  rpt (gen_tac ORELSE disch_tac) >>
  gvs [Once CL_nestPos_CheckCM_def, Once CL_StateT_bind_ok, CL_StateT_if_apply, LET_THM] >>
  rename1 `((CL_Cached_sharedOpsC _ _).whnf env dep e) s0 = CL_Except_ok (w,s1)` >>
  `CL_Cached_CSOK CL_CheckMode_verified F env s1 /\
   CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).whnf env dep e) w /\
   CL_Expr_WScoped dep w` by
    metis_tac [REWRITE_RULE [CL_Triple_CheckCM_run] CL_Cached_whnfS_spec] >>
  PURE_ONCE_REWRITE_TAC [CL_nestPos_FueledM_def] >> simp [LET_THM] >>
  match_mp_tac (Q.ISPEC `w : CL_Expr` nest14_run_post_bind) >>
  simp [nest14_fueled_whnf_ok] >> conj_tac
  >- nest14_ok_tac [nest14_nestPos_ok, nest14_nestCont_ok] >>
  Cases_on `~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) w` >>
  gvs [LET_THM, CL_StateT_pure_apply, CL_Cached_Runs_pure] >-
    (rename1 `CL_Expr_WScoped dep w` >>
     Cases_on `CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) e` >> gvs []) >>
  Cases_on `w` >> gvs [LET_THM, pairTheory.UNCURRY] >>
  TRY
    (qpat_x_assum `CL_Expr_WScoped dep (CL_Expr_forallE _ _)` mp_tac >>
     simp [CL_Expr_WScoped_def] >> strip_tac >>
     gvs [CL_StateT_bind_ok, CL_StateT_pure_apply, CL_StateT_throw_apply, CL_StateT_if_apply, AllCaseEqs()] >>
     rename1 `CL_nestPos_CheckCM _ _ _ _ _ _ _ (CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0) _ s1 = CL_Except_ok (xx,s2)` >>
     `CL_Expr_WScoped (dep + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0)` by
       metis_tac [CL_Cached_wscoped_open] >>
     `CL_Cached_CSOK CL_CheckMode_verified F env s2 /\
      CL_Cached_Runs
        (CL_nestPos_FueledM (CL_fueledOpsM CL_CheckMode_verified) env ctx fuel prog (dep+1) (kb+1)
          (CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0) st) xx /\
      CL_Expr_WScoped (dep+1) (FST (SND xx))` by metis_tac [] >>
     PairCases_on `xx` >> gvs [CL_Expr_WScoped_def, CL_WScoped_abstract1] >>
     match_mp_tac (Q.ISPEC `(xx0:CL_NestFieldKind,xx1:CL_Expr,xx2:CL_NestState)` nest14_runs_bind) >>
     simp [nest14_nestPos_ok, CL_FueledM_ok_pure, CL_Cached_Runs_pure]) >>
  qmatch_asmsub_abbrev_tac `CL_Expr_getAppFn ww` >>
  Cases_on `CL_Expr_getAppFn ww` >>
  TRY (rename1 `CL_Expr_getAppFn ww = CL_Expr_fvar idx _` >>
       Cases_on `CL_nestHoleAt ctx prog idx`) >>
  gvs [LET_THM, pairTheory.UNCURRY, CL_StateT_bind_ok, CL_StateT_pure_apply,
       CL_StateT_throw_apply, CL_StateT_if_apply, AllCaseEqs(), CL_Cached_Runs_pure] >>
  rename1 `CL_nestCont_CheckCM _ _ _ _ _ _ cnm cul (CL_Expr_getAppArgs ww) _ s1 = CL_Except_ok (xx,s')` >>
  `CL_Cached_AllWS dep (CL_Expr_getAppArgs ww)` by metis_tac [CL_Cached_allWS_getAppArgs] >>
  `CL_Cached_CSOK CL_CheckMode_verified F env s' /\
   CL_Cached_Runs
     (CL_nestCont_FueledM ctx (CL_fueledOpsM CL_CheckMode_verified) env
        (CL_nestPos_FueledM (CL_fueledOpsM CL_CheckMode_verified) env ctx fuel)
        prog kb cnm cul (CL_Expr_getAppArgs ww) st) xx` by
    (mp_tac (Q.SPECL [`env`,
       `CL_nestPos_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env ctx fuel`,
       `CL_nestPos_FueledM (CL_fueledOpsM CL_CheckMode_verified) env ctx fuel`] CL_Cached_nestContS_spec) >>
     simp [nest14_nestPos_ok] >> disch_then (qspec_then `ctx` mp_tac) >>
     simp [CL_Cached_RecSpec_def, CL_Triple_CheckCM_run] >>
     disch_then (fn spec => first_assum (fn ih => mp_tac (MP spec ih))) >>
     disch_then (qspecl_then [`prog`, `kb`, `cnm`, `cul`, `CL_Expr_getAppArgs ww`, `dep`] mp_tac) >>
     simp [] >> disch_then (qspecl_then [`st`, `s1`] mp_tac) >>
     simp [] >> disch_then drule >> simp []) >>
  PairCases_on `xx` >> gvs [] >>
  match_mp_tac (Q.ISPEC `(xx0:CL_NestFieldKind,xx1:CL_NestState)` nest14_runs_bind) >>
  simp [nest14_nestPos_ok, nest14_nestCont_ok, CL_FueledM_ok_pure, CL_Cached_Runs_pure]
QED
