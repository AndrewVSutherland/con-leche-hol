Theory CL3_Verify_Cached_NestPosC_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Cached_CheckerC CLT_Kernel_Env
  CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Cached_StateC CL_Verify_Shift_1
  CLT_Kernel_ExprOps CLT3_Kernel_CoreDefs CLT_Kernel_Name CLT_Kernel_Level CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_Core CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_BridgeDecl_1
  CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5
  CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9
  CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13
  CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17
  CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Verify_Cached_SimCS_1 CL3_Verify_Inductives_NestScope_1
  CL3_Verify_Inductives_NestScope_2 CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2
  CL3_Verify_Cached_NestPosC_3 CL3_Verify_Mono_3 CL3_Kernel_Inductives_Positivity_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());
val run_rule = SIMP_RULE (srw_ss ()) [CL_Triple_CheckCM_run];

(* Lean: ConLeche.Cached.reducedFormerRunS_spec  Verify_Cached_NestPosC.lean:122 *)
Theorem CL_Cached_reducedFormerRunS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(cv:CL_ConstantVal) (n:num) (s0:CL_Cached_CState).
       CL_Expr_WScoped 0 cv.type ==>
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_reducedFormer_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env cv n)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_ConstantVal) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs (CL_reducedFormer_FueledM (CL_fueledOpsM CL_CheckMode_verified) env cv n) v))
Proof
  simp [CL_Triple_CheckCM_run, CL_reducedFormer_CheckCM_def, CL_StateT_bind_ok] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  rename1 `CL_whnfTelescope_CheckCM _ _ _ _ _ _ = CL_Except_ok (p, _)` >>
  PairCases_on `p` >>
  drule_all (run_rule CL_Cached_whnfTelescopeS_spec) >>
  strip_tac >> gvs [CL_StateT_pure_apply] >>
  qpat_x_assum `CL_Cached_Runs _ _` (strip_assume_tac o REWRITE_RULE [CL_Cached_Runs_def]) >>
  simp [CL_reducedFormer_FueledM_def, CL_Cached_Runs_def, CL_FueledM_bind_def] >>
  rename1 `CL_whnfTelescope_FueledM _ _ _ _ _ fuel = _` >>
  qexists_tac `fuel` >> simp [CL_Except_bind_simps, CL_FueledM_pure_def]
QED

(* Lean: ConLeche.Cached.reducedFormerS_spec  Verify_Cached_NestPosC.lean:131 *)
Theorem CL_Cached_reducedFormerS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(cv:CL_ConstantVal) (n:num) (s0:CL_Cached_CState).
       CL_Expr_WScoped 0 cv.type ==>
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_reducedFormer_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env cv n)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_ConstantVal) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs (CL_reducedFormer_FueledM (CL_fueledOpsM CL_CheckMode_verified) env cv n) v /\
            ~CL_Expr_hasFvar v.type))
Proof
  simp [CL_Triple_CheckCM_run] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  drule_all (run_rule CL_Cached_reducedFormerRunS_spec) >>
  strip_tac >> simp [] >> irule CL_Cached_Runs_reducedFormer_hasFvar >>
  metis_tac [CL_Expr_not_hasFvar_of_fvarsBelow_zero, CL_Expr_WScoped_fvarsBelow]
QED

(* Lean: ConLeche.Cached.familyTelescopeS_spec  Verify_Cached_NestPosC.lean:143 *)
Theorem CL_Cached_familyTelescopeS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(cv:CL_ConstantVal) (caps:CL_IndCaps) (s0:CL_Cached_CState).
       ~CL_Expr_hasFvar cv.type ==>
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_familyTelescope_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env cv caps)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs (CL_familyTelescope_FueledM (CL_fueledOpsM CL_CheckMode_verified) env cv caps) v /\
            ~CL_Expr_hasFvar v))
Proof
  simp [CL_Triple_CheckCM_run, CL_familyTelescope_CheckCM_def, CL_familyTelescope_FueledM_def] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >> Cases_on `CL_formerDefHeaded cv` >>
  gvs [CL_StateT_pure_apply, CL_StateT_bind_ok, CL_Cached_Runs_pure] >>
  `CL_Expr_WScoped 0 cv.type` by metis_tac [CL_Expr_WScoped_of_not_hasFvar] >>
  drule_all (run_rule CL_Cached_reducedFormerS_spec) >>
  strip_tac >> simp [] >>
  qpat_x_assum `CL_Cached_Runs _ _` (strip_assume_tac o REWRITE_RULE [CL_Cached_Runs_def]) >>
  simp [CL_Cached_Runs_def, CL_FueledM_bind_def] >>
  rename1 `CL_reducedFormer_FueledM _ _ _ _ fuel = _` >>
  qexists_tac `fuel` >> simp [CL_Except_bind_simps, CL_FueledM_pure_def]
QED

Theorem nestpos_core_fuel_ok[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e) /\
  CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d e t) /\
  CL_FueledM_ok ((CL_fueledOpsM mode).whnf env d e)
Proof
  simp [CL_FueledM_ok_def, CL_fueledOpsM_def] >>
  metis_tac [CL_inferTypeCore_mono, CL_isDefEqCore_mono, CL_whnf_mono]
QED

Theorem nestpos_telescope_fuel_ok[local]:
  !n i e. CL_FueledM_ok (CL_whnfTelescope_FueledM (CL_fueledOpsM mode) env i n e)
Proof
  Induct >> rw [CL_whnfTelescope_FueledM_def] >>
  irule CL_FueledM_ok_bind >> simp [nestpos_core_fuel_ok] >>
  Cases >> simp [CL_FueledM_ok_pure, CL_FueledM_ok_throw] >>
  rpt gen_tac >> irule CL_FueledM_ok_bind >> simp [] >>
  PairCases >> simp [CL_FueledM_ok_pure]
QED

Theorem nestpos_family_fuel_ok[local]:
  CL_FueledM_ok (CL_familyTelescope_FueledM (CL_fueledOpsM mode) env cv caps)
Proof
  simp [CL_familyTelescope_FueledM_def, CL_reducedFormer_FueledM_def] >>
  IF_CASES_TAC >> simp [CL_FueledM_ok_pure] >>
  irule CL_FueledM_ok_bind >> simp [CL_FueledM_ok_pure] >>
  irule CL_FueledM_ok_bind >> simp [nestpos_telescope_fuel_ok] >>
  PairCases >> simp [CL_FueledM_ok_pure]
QED

Theorem nestpos_spine_fuel_ok[local]:
  !ds t. CL_FueledM_ok (CL_checkSpineAt_FueledM (CL_fueledOpsM mode) env d t ds)
Proof
  Induct >> simp [CL_checkSpineAt_FueledM_def, CL_FueledM_ok_pure] >>
  gen_tac >> Cases >> simp [CL_FueledM_ok_throw] >>
  rpt gen_tac >> irule CL_FueledM_ok_bind >> simp [nestpos_core_fuel_ok] >>
  gen_tac >> irule CL_FueledM_ok_bind >> simp [nestpos_core_fuel_ok] >>
  Cases >> simp [] >> irule CL_FueledM_ok_bind >> simp [CL_FueledM_ok_throw]
QED

(* Lean: ConLeche.Cached.checkSpineAtS_spec  Verify_Cached_NestPosC.lean:154 *)
Theorem CL_Cached_checkSpineAtS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(d:num) (ds:CL_Expr list) (TT:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Cached_AllWS d ds ==>
       CL_Expr_WScoped d TT ==>
       CL_Triple_CheckCM
         (CL_checkSpineAt_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env d TT ds)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs (CL_checkSpineAt_FueledM (CL_fueledOpsM CL_CheckMode_verified) env d TT ds) v))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  pop_assum mp_tac >> pop_assum mp_tac >> pop_assum mp_tac >>
  qid_spec_tac `s0` >> qid_spec_tac `TT` >> qid_spec_tac `ds` >>
  Induct >> simp [CL_Triple_CheckCM_run, CL_checkSpineAt_CheckCM_def,
                  CL_checkSpineAt_FueledM_def, CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  gen_tac >> Cases >>
  simp [CL_StateT_throw_apply, CL_StateT_bind_ok, CL_Cached_AllWS_cons_eq, CL_Expr_WScoped_def] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  drule_all (run_rule CL_Cached_inferS_spec) >> strip_tac >>
  drule_all (run_rule CL_Cached_defeqS_spec) >> strip_tac >>
  rename1 `_ = CL_Except_ok (r:bool, _)` >> Cases_on `r` >>
  gvs [CL_StateT_bind_ok, CL_StateT_throw_apply] >>
  rename1 `CL_checkSpineAt_CheckCM _ _ _ (CL_Expr_instantiate1 body arg 0) _ _ = _` >>
  `CL_Expr_WScoped d (CL_Expr_instantiate1 body arg 0)` by metis_tac [CL_Expr_WScoped_instantiate1_gen] >>
  fs [CL_Triple_CheckCM_run] >>
  first_x_assum (drule_all_then strip_assume_tac) >> simp [] >>
  irule CL_Cached_Runs_bind >> simp [nestpos_core_fuel_ok] >>
  conj_tac >- (gen_tac >> irule CL_FueledM_ok_bind >> simp [nestpos_core_fuel_ok] >>
                Cases >> simp [nestpos_spine_fuel_ok] >>
                irule CL_FueledM_ok_bind >> simp [CL_FueledM_ok_throw, nestpos_spine_fuel_ok]) >>
  qexists_tac `ta` >> simp [] >>
  irule CL_Cached_Runs_bind >> simp [nestpos_core_fuel_ok] >>
  conj_tac >- (Cases >> simp [nestpos_spine_fuel_ok] >>
                irule CL_FueledM_ok_bind >> simp [CL_FueledM_ok_throw, nestpos_spine_fuel_ok]) >>
  qexists_tac `T` >> simp []
QED

Theorem nestpos_key_fuel_ok[local]:
  CL_FueledM_ok (CL_familyKeyCheck_FueledM (CL_fueledOpsM mode) env findQ d c us ds)
Proof
  Cases_on `findQ c` >> simp [CL_familyKeyCheck_FueledM_def, CL_FueledM_ok_throw] >>
  Cases_on `x` >> simp [CL_FueledM_ok_throw] >>
  IF_CASES_TAC >> irule CL_FueledM_ok_bind >>
  simp [CL_FueledM_ok_bind, CL_FueledM_ok_throw, nestpos_family_fuel_ok, nestpos_spine_fuel_ok]
QED

Theorem nestpos_keys_fuel_ok[local]:
  !cs. CL_FueledM_ok (CL_familyKeyChecks_FueledM (CL_fueledOpsM mode) env findQ d us ds cs)
Proof
  Induct >> simp [CL_familyKeyChecks_FueledM_def, CL_FueledM_ok_pure] >>
  rpt strip_tac >> irule CL_FueledM_ok_bind >> simp [nestpos_key_fuel_ok]
QED

(* Lean: ConLeche.Cached.familyKeyCheckS_spec  Verify_Cached_NestPosC.lean:172 *)
Theorem CL_Cached_familyKeyCheckS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(findQ:CL_Name -> CL_ConstantInfo option).
       (!(n:CL_Name) (ci:CL_ConstantInfo).
          findQ n = SOME ci ==> ~CL_Expr_hasFvar (CL_ConstantInfo_toConstantVal ci).type) ==>
       (!(d:num) (c:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (s0:CL_Cached_CState).
          CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
          CL_Cached_AllWS d ds ==>
          CL_Triple_CheckCM
            (CL_familyKeyCheck_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env findQ
               d
               c
               us
               ds)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:unit) (s':CL_Cached_CState).
               CL_Cached_CSOK CL_CheckMode_verified F env s' /\
               CL_Cached_Runs
                 (CL_familyKeyCheck_FueledM (CL_fueledOpsM CL_CheckMode_verified) env findQ d c us ds)
                 v)))
Proof
  simp [CL_Triple_CheckCM_run] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  Cases_on `findQ c` >>
  gvs [CL_familyKeyCheck_CheckCM_def, CL_familyKeyCheck_FueledM_def, CL_StateT_throw_apply] >>
  Cases_on `x` >>
  gvs [CL_familyKeyCheck_CheckCM_def, CL_familyKeyCheck_FueledM_def, CL_StateT_throw_apply] >>
  IF_CASES_TAC >> gvs [CL_StateT_bind_ok, CL_StateT_throw_apply] >>
  rename1 `findQ c = SOME (CL_ConstantInfo_indInfo cv caps)` >>
  `~CL_Expr_hasFvar cv.type` by metis_tac [CL_ConstantInfo_toConstantVal_def] >>
  drule_all (run_rule CL_Cached_familyTelescopeS_spec) >> strip_tac >>
  imp_res_tac CL_Cached_wscoped_instLevels >>
  rename1 `CL_Cached_Runs (CL_familyTelescope_FueledM _ _ _ _) ty` >>
  `CL_Expr_WScoped d (CL_Expr_instantiateLevelParams cv.levelParams us ty)`
    by metis_tac [CL_Cached_wscoped_instLevels] >>
  drule_all (run_rule CL_Cached_checkSpineAtS_spec) >> strip_tac >> simp [] >>
  irule CL_Cached_Runs_bind >> simp [nestpos_family_fuel_ok, nestpos_spine_fuel_ok] >>
  qexists_tac `ty` >> simp []
QED

(* Lean: ConLeche.Cached.familyKeyChecksS_spec  Verify_Cached_NestPosC.lean:185 *)
Theorem CL_Cached_familyKeyChecksS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(findQ:CL_Name -> CL_ConstantInfo option).
       (!(n:CL_Name) (ci:CL_ConstantInfo).
          findQ n = SOME ci ==> ~CL_Expr_hasFvar (CL_ConstantInfo_toConstantVal ci).type) ==>
       (!(d:num) (us:CL_Level list) (ds:CL_Expr list).
          CL_Cached_AllWS d ds ==>
          (!(cs:CL_Name list) (s0:CL_Cached_CState).
             CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
             CL_Triple_CheckCM
               (CL_familyKeyChecks_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env
                  findQ
                  d
                  us
                  ds
                  cs)
               (\(s:CL_Cached_CState). s = s0)
               (\(v:unit) (s':CL_Cached_CState).
                  CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                  CL_Cached_Runs
                    (CL_familyKeyChecks_FueledM (CL_fueledOpsM CL_CheckMode_verified) env findQ d us ds cs)
                    v))))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >> Induct >>
  simp [CL_Triple_CheckCM_run, CL_familyKeyChecks_CheckCM_def, CL_familyKeyChecks_FueledM_def,
        CL_StateT_pure_apply, CL_Cached_Runs_pure, CL_StateT_bind_ok] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  drule_all (run_rule CL_Cached_familyKeyCheckS_spec) >> strip_tac >>
  fs [CL_Triple_CheckCM_run] >>
  first_x_assum (drule_all_then strip_assume_tac) >> simp [] >>
  irule CL_Cached_Runs_bind >> simp [nestpos_key_fuel_ok, nestpos_keys_fuel_ok] >>
  qexists_tac `()` >> gvs []
QED

Theorem nestpos_unwrap_fuel_ok[local]:
  CL_FueledM_ok (CL_unwrapOr_FueledM oo err) /\
  CL_FueledM_ok (CL_liftFueled_FueledM what oo)
Proof
  Cases_on `oo` >> simp [CL_unwrapOr_FueledM_def, CL_liftFueled_FueledM_def,
                       CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem nestpos_inst_fuel_ok[local]:
  CL_FueledM_ok (CL_nestInstType_FueledM ctx (CL_fueledOpsM mode) env hi key)
Proof
  simp [CL_nestInstType_FueledM_def] >>
  rpt (CHANGED_TAC (simp [nestpos_unwrap_fuel_ok, nestpos_family_fuel_ok,
                          CL_FueledM_ok_throw, CL_FueledM_ok_pure]) ORELSE
       (irule CL_FueledM_ok_bind >> conj_tac) ORELSE
       PairCases ORELSE gen_tac ORELSE IF_CASES_TAC)
QED

Theorem nestpos_grow_fuel_ok[local]:
  !cs grp. CL_FueledM_ok (CL_nestGrowGroup_FueledM ctx (CL_fueledOpsM mode) env hi us ds cs grp)
Proof
  Induct >> simp [CL_nestGrowGroup_FueledM_def, CL_FueledM_ok_pure] >>
  rpt strip_tac >> irule CL_FueledM_ok_bind >> simp [nestpos_inst_fuel_ok] >>
  PairCases >> simp []
QED

Theorem nestpos_no_occurrence[local]:
  !P xs. EVERY ($~ o P) xs ==> ~EXISTS P xs
Proof
  simp [EVERY_MEM, EXISTS_MEM, combinTheory.o_DEF] >> metis_tac []
QED

(* Lean: ConLeche.Cached.nestInstTypeS_spec  Verify_Cached_NestPosC.lean:205 *)
Theorem CL_Cached_nestInstTypeS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(ctx:CL_NestCtx).
       CL_NestCtxOk ctx ==>
       (!(s0:CL_Cached_CState).
          CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
          (!(hi:num) (key:CL_NestKey).
             CL_Triple_CheckCM
               (CL_nestInstType_CheckCM ctx (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env
                  hi
                  key)
               (\(s:CL_Cached_CState). s = s0)
               (\(v:num # CL_Expr) (s':CL_Cached_CState).
                  CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                  CL_Cached_Runs
                    (CL_nestInstType_FueledM ctx (CL_fueledOpsM CL_CheckMode_verified) env hi key)
                    v /\
                  CL_Cached_InstWS key.ds (SND v)))))
Proof
  simp [CL_Triple_CheckCM_run] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  Cases_on `ctx.findQ key.cname` >>
  gvs [CL_nestInstType_CheckCM_def, CL_nestInstType_FueledM_def, CL_unwrapOr_def,
       CL_StateT_bind_ok, CL_StateT_throw_apply] >>
  rename1 `ctx.findQ key.cname = SOME ci` >> Cases_on `ci` >>
  gvs [CL_unwrapOr_def, CL_StateT_pure_apply, CL_StateT_throw_apply] >>
  rename1 `ctx.findQ key.cname = SOME (CL_ConstantInfo_indInfo cv caps)` >>
  Cases_on `LENGTH key.lvls = LENGTH cv.levelParams` >>
  gvs [CL_StateT_bind_ok, CL_StateT_throw_apply] >>
  `~CL_Expr_hasFvar cv.type` by metis_tac [CL_Cached_nestCtx_find_closed] >>
  drule_all (run_rule CL_Cached_familyTelescopeS_spec) >> strip_tac >>
  rename1 `CL_Cached_Runs (CL_familyTelescope_FueledM _ _ _ _) tyC` >>
  Cases_on `IS_SOME (CL_Expr_stripPis (LENGTH key.ds) tyC)` >>
  gvs [CL_StateT_bind_ok, CL_StateT_throw_apply] >>
  Cases_on `CL_instPisWith key.ds (CL_Expr_instantiateLevelParams cv.levelParams key.lvls tyC)` >>
  gvs [CL_unwrapOr_def, CL_StateT_pure_apply, CL_StateT_throw_apply] >>
  rename1 `CL_instPisWith _ _ = SOME ty` >>
  Cases_on `SND (CL_Expr_piBinders ty)` >>
  gvs [CL_unwrapOr_def, CL_StateT_pure_apply, CL_StateT_throw_apply] >>
  rename1 `SND (CL_Expr_piBinders ty) = CL_Expr_sort lev` >>
  Cases_on `EXISTS (\b. CL_Expr_nestOcc ctx.names ctx.nP hi b) (FST (CL_Expr_piBinders ty))` >>
  gvs [CL_StateT_bind_ok, CL_StateT_throw_apply] >>
  Cases_on `CL_Level_isEquiv lev ctx.sort` >>
  gvs [CL_liftFueled_def, CL_StateT_pure_apply, CL_StateT_throw_apply] >>
  rename1 `CL_Level_isEquiv lev ctx.sort = SOME (r:bool)` >> Cases_on `r` >> gvs [CL_StateT_bind_ok, CL_StateT_pure_apply, CL_StateT_throw_apply] >>
  conj_tac >- (
    qpat_x_assum `CL_Cached_Runs _ _` (strip_assume_tac o REWRITE_RULE [CL_Cached_Runs_def]) >>
    simp [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_unwrapOr_FueledM_def, CL_FueledM_pure_def] >>
    rename1 `CL_familyTelescope_FueledM _ _ _ _ fuel = _` >>
    qexists_tac `fuel` >>
    simp [CL_Except_bind_simps, CL_unwrapOr_FueledM_def, CL_liftFueled_FueledM_def,
          CL_FueledM_pure_def] >>
    drule_then assume_tac nestpos_no_occurrence >> ASM_SIMP_TAC bool_ss []) >>
  metis_tac [CL_Cached_instWS_instPisWith]
QED

(* Lean: ConLeche.Cached.nestGrowGroupS_spec  Verify_Cached_NestPosC.lean:217 *)
Theorem CL_Cached_nestGrowGroupS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(ctx:CL_NestCtx).
       CL_NestCtxOk ctx ==>
       (!(hi:num) (us:CL_Level list) (ds:CL_Expr list) (cs:CL_Name list) (grp:(CL_Name # CL_Expr) list) (s0:CL_Cached_CState).
          CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
          CL_Cached_ListAll (CL_Cached_GrpWS ds) grp ==>
          CL_Triple_CheckCM
            (CL_nestGrowGroup_CheckCM ctx (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env hi
               us
               ds
               cs
               grp)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:(CL_Name # CL_Expr) list) (s':CL_Cached_CState).
               CL_Cached_CSOK CL_CheckMode_verified F env s' /\
               CL_Cached_Runs
                 (CL_nestGrowGroup_FueledM ctx (CL_fueledOpsM CL_CheckMode_verified) env hi us ds cs grp)
                 v /\
               CL_Cached_ListAll (CL_Cached_GrpWS ds) v)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  pop_assum mp_tac >> pop_assum mp_tac >>
  qid_spec_tac `s0` >> qid_spec_tac `grp` >> qid_spec_tac `cs` >>
  Induct >> simp [CL_Triple_CheckCM_run, CL_nestGrowGroup_CheckCM_def, CL_nestGrowGroup_FueledM_def,
                  CL_StateT_pure_apply, CL_Cached_Runs_pure, CL_StateT_bind_ok] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  drule_all (run_rule CL_Cached_nestInstTypeS_spec) >> strip_tac >>
  rename1 `CL_Cached_Runs (CL_nestInstType_FueledM _ _ _ _ _) p` >> PairCases_on `p` >> gvs [] >>
  `CL_Cached_ListAll (CL_Cached_GrpWS ds) (grp ++ [(h,p1)])`
    by simp [CL_Cached_ListAll_append_eq, CL_Cached_ListAll_cons_eq, CL_Cached_ListAll_nil_eq, CL_Cached_GrpWS_def] >>
  fs [CL_Triple_CheckCM_run] >>
  first_x_assum (drule_all_then strip_assume_tac) >> simp [] >>
  irule CL_Cached_Runs_bind >> simp [nestpos_inst_fuel_ok] >>
  conj_tac >- (PairCases >> simp [nestpos_grow_fuel_ok]) >>
  qexists_tac `(p0,p1)` >> simp []
QED

(* Lean: ConLeche.Cached.nestGroupCtorsS_spec  Verify_Cached_NestPosC.lean:236 *)
Theorem CL_Cached_nestGroupCtorsS_spec:
  !(mode:CL_CheckMode) (env:CL_Env) (ctx:CL_NestCtx).
    CL_NestCtxOk ctx ==>
    (!(nPc:num) (cs:CL_Name list) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode F env s0 ==>
       CL_Triple_CheckCM (CL_nestGroupCtors ctx nPc cs) (\(s:CL_Cached_CState). s = s0)
         (\(v:(CL_ConstantVal # num) list) (s':CL_Cached_CState).
            CL_Cached_CSOK mode F env s' /\
            CL_Cached_Runs (CL_nestGroupCtors_FueledM ctx nPc cs) v /\
            CL_Cached_ListAll CL_Cached_CtorClosed v))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  pop_assum mp_tac >> qid_spec_tac `s0` >> qid_spec_tac `cs` >>
  Induct >> simp [CL_Triple_CheckCM_run, CL_nestGroupCtors_def, CL_nestGroupCtors_FueledM_def,
                  CL_StateT_pure_apply, CL_Cached_Runs_pure, CL_Cached_ListAll_nil_eq] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  rename1 `CL_nestContainer ctx c` >> Cases_on `CL_nestContainer ctx c` >>
  gvs [CL_unwrapOr_def, CL_StateT_bind_ok, CL_StateT_pure_apply, CL_StateT_throw_apply] >>
  PairCases_on `x` >> gvs [] >>
  Cases_on `x0 = nPc \/ NULL x1` >> gvs [CL_StateT_bind_ok, CL_StateT_pure_apply, CL_StateT_throw_apply] >>
  drule_all CL_Cached_nestContainer_closed >> strip_tac >>
  fs [CL_Triple_CheckCM_run] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  gvs [CL_Cached_ListAll_append_eq] >>
  qpat_x_assum `CL_Cached_Runs _ _` (strip_assume_tac o REWRITE_RULE [CL_Cached_Runs_def]) >>
  simp [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_unwrapOr_FueledM_def, CL_FueledM_pure_def] >>
  rename1 `CL_nestGroupCtors_FueledM _ _ _ fuel = _` >>
  qexists_tac `fuel` >> simp [CL_Except_bind_simps]
QED

(* Lean: ConLeche.Cached.RecSpec  Verify_Cached_NestPosC.lean:260 *)
Definition CL_Cached_RecSpec_def:
  (CL_Cached_RecSpec : CL_CheckMode -> CL_Env -> (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) -> (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> bool)
    (mode:CL_CheckMode)
    (env:CL_Env)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except)
    (rec':CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) <=>
    !(prog:CL_NestHole list) (dep:num) (kb:num) (e:CL_Expr) (st:CL_NestState) (s0:CL_Cached_CState).
      CL_Cached_CSOK mode F env s0 ==>
      CL_Expr_WScoped dep e ==>
      CL_Triple_CheckCM (rec prog dep kb e st) (\(s:CL_Cached_CState). s = s0)
        (\(v:CL_NestFieldKind # (CL_Expr # CL_NestState)) (s':CL_Cached_CState).
           CL_Cached_CSOK mode F env s' /\
           CL_Cached_Runs (rec' prog dep kb e st) v /\
           CL_Expr_WScoped dep (FST (SND v)))
End

(* Lean: ConLeche.Cached.RecSpec.triple  Verify_Cached_NestPosC.lean:277 *)
Theorem CL_Cached_RecSpec_triple:
  !(mode:CL_CheckMode) (env:CL_Env) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) (rec':CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    (!(a0:CL_NestHole list) (a1:num) (a2:num) (a3:CL_Expr) (a4:CL_NestState).
       CL_FueledM_ok (rec' a0 a1 a2 a3 a4)) ==>
    CL_Cached_RecSpec mode env rec rec' ==>
    (!(prog:CL_NestHole list) (dep:num) (kb:num) (e:CL_Expr) (st:CL_NestState) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode F env s0 ==>
       CL_Expr_WScoped dep e ==>
       CL_Triple_CheckCM (rec prog dep kb e st) (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_NestFieldKind # (CL_Expr # CL_NestState)) (s':CL_Cached_CState).
            CL_Cached_CSOK mode F env s' /\
            CL_Cached_Runs (rec' prog dep kb e st) v /\
            CL_Expr_WScoped dep (FST (SND v))))
Proof
  simp [CL_Cached_RecSpec_def]
QED
