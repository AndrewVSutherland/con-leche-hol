Theory CL3_Verify_Cached_NestPosC_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Cached_CheckerC
  CLT_Kernel_Env CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Cached_StateC
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
  CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3
  CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7
  CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11
  CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15
  CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_SimCS_1 CL3_Verify_Cached_NestPosC_1
  CL3_Verify_Mono_3 CL_Verify_Shift_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem nestpos_whnf_fueled_ok:
  !env i e. CL_FueledM_ok ((CL_fueledOpsM CL_CheckMode_verified).whnf env i e)
Proof
  simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >> metis_tac [CL_whnf_mono]
QED

Theorem nestpos_telescope_fueled_ok:
  !n env i e.
    CL_FueledM_ok (CL_whnfTelescope_FueledM (CL_fueledOpsM CL_CheckMode_verified) env i n e)
Proof
  Induct_on `n` >> simp [Once CL_whnfTelescope_FueledM_def] >>
  rpt gen_tac >> irule CL_FueledM_ok_bind >>
  simp [nestpos_whnf_fueled_ok] >>
  Cases >> simp [CL_FueledM_ok_pure, CL_FueledM_ok_throw] >>
  irule CL_FueledM_ok_bind >> simp [] >> Cases >> simp [CL_FueledM_ok_pure]
QED

Theorem nestpos_telescope_open_scoped:
  !i dom body. CL_Expr_WScoped i (CL_Expr_forallE dom body) ==>
    CL_Expr_WScoped (i + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar i dom) 0)
Proof
  simp [CL_Cached_wscoped_forallE_eq] >> rpt strip_tac >>
  irule CL_Expr_WScoped_instantiate1_gen >>
  simp [CL_Cached_wscoped_fvar_eq] >>
  irule CL_Expr_WScoped_mono >> qexists_tac `i` >> simp []
QED

Theorem nestpos_whnf_shared_run:
  !env i e s0 r s1.
    CL_EnvWF env /\ CL_Cached_CSOK CL_CheckMode_verified F env s0 /\
    CL_Expr_WScoped i e /\
    (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)).whnf env i e s0 = CL_Except_ok (r,s1) ==>
    CL_Cached_CSOK CL_CheckMode_verified F env s1 /\
    CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).whnf env i e) r /\
    CL_Expr_WScoped i r
Proof
  metis_tac [SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_whnfS_spec]
QED

Theorem nestpos_runs_step:
  !a x f b. CL_FueledM_ok x /\ CL_FueledM_ok (f a) /\
  CL_Cached_Runs x a /\ CL_Cached_Runs (f a) b ==>
  CL_Cached_Runs (CL_FueledM_bind x f) b
Proof
  simp [CL_FueledM_ok_def, CL_Cached_Runs_def, CL_FueledM_bind_def,
        CL_Except_bind_ok] >> rpt strip_tac >>
  qexists_tac `MAX FF FF'` >> qexists_tac `a` >>
  metis_tac [MAX_DEF, arithmeticTheory.NOT_LESS, arithmeticTheory.LESS_IMP_LESS_OR_EQ,
             arithmeticTheory.LESS_EQ_REFL]
QED

(* Lean: ConLeche.Cached.whnfTelescopeS_spec  Verify_Cached_NestPosC.lean:94 *)
Theorem CL_Cached_whnfTelescopeS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(i:num) (n:num) (e:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Expr_WScoped i e ==>
       CL_Triple_CheckCM
         (CL_whnfTelescope_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env i n e)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr list # CL_Level) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs (CL_whnfTelescope_FueledM (CL_fueledOpsM CL_CheckMode_verified) env i n e) v))
Proof
  gen_tac >> strip_tac >> rpt gen_tac >>
  qid_spec_tac `s0` >> qid_spec_tac `e` >> qid_spec_tac `i` >>
  Induct_on `n` >> rpt gen_tac >> strip_tac >> strip_tac >>
  simp [CL_Triple_CheckCM_run, Once CL_whnfTelescope_CheckCM_def,
        CL_StateT_bind_ok] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  drule_all nestpos_whnf_shared_run >> strip_tac >>
  rename1 `(CL_Cached_sharedOpsC _ _).whnf env i e s0 = CL_Except_ok (w,s1)` >>
  Cases_on `w` >>
  gvs [CL_StateT_throw_apply, CL_StateT_pure_apply, CL_StateT_bind_ok]
  >- (rename1 `CL_Cached_Runs _ (CL_Expr_sort lev)` >>
      simp [Once CL_whnfTelescope_FueledM_def] >>
      match_mp_tac (ISPEC ``CL_Expr_sort lev`` nestpos_runs_step) >>
      fs [nestpos_whnf_fueled_ok, CL_FueledM_ok_pure, CL_Cached_Runs_pure]) >>
  rename1 `CL_Cached_Runs _ (CL_Expr_forallE dom body)` >>
  rename1 `CL_whnfTelescope_CheckCM _ _ _ _ _ _ = CL_Except_ok (bslev,s2)` >>
  PairCases_on `bslev` >> gvs [CL_StateT_pure_apply] >>
  rename1 `CL_whnfTelescope_CheckCM _ _ _ _ _ _ = CL_Except_ok ((bs,lev),sf)` >>
  `CL_Expr_WScoped (i + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar i dom) 0)` by
    metis_tac [nestpos_telescope_open_scoped] >>
  qpat_x_assum `!i e s0. _`
    (qspecl_then [`i + 1`, `CL_Expr_instantiate1 body (CL_Expr_fvar i dom) 0`, `s1`] mp_tac) >>
  simp [CL_Triple_CheckCM_run] >> strip_tac >>
  simp [Once CL_whnfTelescope_FueledM_def] >>
  match_mp_tac (ISPEC ``CL_Expr_forallE dom body`` nestpos_runs_step) >>
  simp [nestpos_whnf_fueled_ok] >>
  conj_tac >- (irule CL_FueledM_ok_bind >> simp [nestpos_telescope_fueled_ok] >>
                Cases >> simp [CL_FueledM_ok_pure]) >>
  match_mp_tac (ISPEC ``(bs:CL_Expr list,lev:CL_Level)`` nestpos_runs_step) >>
  simp [nestpos_telescope_fueled_ok, CL_FueledM_ok_pure, CL_Cached_Runs_pure]
QED
