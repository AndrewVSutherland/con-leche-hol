Theory CL3_Verify_Cached_DiscC4_22
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Cached_CoreC
  CLT_Kernel_Env CLT_Verify_Shift CLT3_Cached_StateC CLT_Verify_EnvWF CLT_Kernel_Level CL_Verify_Shift_1
  CLT_Kernel_Name CLT3_Cached_ExprOpsC CLT_Kernel_PropWhen CL_Verify_InstLevels_1 CLT_Kernel_CoreDefs
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_Cached_BinderLoopC_1 CL3_Verify_Cached_BinderLoopC_2 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3
  CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5 CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7
  CL3_Verify_Cached_DiscC1_8 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3
  CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_ProjGuard_1
  CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4
  CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8
  CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12
  CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16
  CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20
  CL3_Verify_Cached_DiscC3_1 CL3_Verify_Cached_DiscC3_2 CL3_Verify_Cached_DiscC3_3 CL3_Verify_Cached_DiscC3_4
  CL3_Verify_Cached_DiscC3_5 CL3_Verify_Cached_DiscC3_6 CL3_Verify_Cached_DiscC3_7 CL3_Verify_Cached_DiscC3_8
  CL3_Verify_Cached_DiscC3_9 CL3_Verify_Cached_DiscC4_1 CL3_Verify_Cached_DiscC4_2 CL3_Verify_Cached_DiscC4_3
  CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6 CL3_Verify_Cached_DiscC4_7 CL3_Verify_Cached_DiscC4_9
  CL3_Verify_Cached_DiscC4_10 CL3_Verify_Cached_DiscC4_11 CL3_Verify_Cached_DiscC4_12
  CL3_Verify_Cached_DiscC4_13 CL3_Verify_Cached_DiscC4_14 CL3_Verify_Cached_DiscC4_15
  CL3_Verify_Cached_DiscC4_16 CL3_Verify_Cached_DiscC4_17 CL3_Verify_Cached_DiscC4_18
  CL3_Verify_Cached_DiscC4_19 CL3_Verify_Cached_DiscC4_20 CL3_Verify_Cached_DiscC4_21 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality sim_relEC_triple:
  CL_Cached_SimC mode eager env s0 (CL_Cached_RelEC d) c p ==>
  CL_Triple_CheckCM c (\s. s = s0)
    (\v s'. CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs p v /\ CL_Expr_WScoped d v)
Proof
  rw [CL_Triple_CheckCM_run, CL_Cached_SimC_def, CL_Cached_Runs_def] >>
  metis_tac [CL_Cached_relEC_inv]
QED

(* Lean: ConLeche.Cached.inferPisC_tail_spec  Verify_Cached_DiscC4.lean:872 *)
Theorem CL_Cached_inferPisC_tail_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (fuel:num) (b:CL_Expr) (ty:CL_Expr) (u:CL_Level) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d ty ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM
         (CL_Cached_inferPisI mode (CL_mkFEnv env) eager f F d fuel b 1 [CL_Expr_fvar d ty] [u])
         (\(s:CL_Cached_CState). s = s0)
         (\(r:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs
              (CL_FueledM_bind
                 ((CL_fueledFns mode eager env).infer (d + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0))
                 (\(r1:CL_Expr).
                    CL_FueledM_bind (CL_ensureSort_FueledM (CL_fueledFns mode eager env) env (d + 1) r1)
                      (\(v:CL_Level). CL_FueledM_pure (CL_Expr_sort (CL_Level_imax u v)))))
              r /\
            CL_Expr_WScoped d r))
Proof
  rpt strip_tac >> irule sim_relEC_triple >>
  irule CL_Cached_inferPisC_tail_sim >> simp [CL_Cached_RelC_def]
QED

(* Lean: ConLeche.Cached.inferLamsC_tail_spec  Verify_Cached_DiscC4.lean:884 *)
Theorem CL_Cached_inferLamsC_tail_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (fuel:num) (b:CL_Expr) (ty:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d ty ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM
         (CL_Cached_inferLamsI mode (CL_mkFEnv env) eager f F d fuel b 1 [CL_Expr_fvar d ty] [ty])
         (\(s:CL_Cached_CState). s = s0)
         (\(r:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs
              (CL_FueledM_bind
                 ((CL_fueledFns mode eager env).infer (d + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0))
                 (\(bt:CL_Expr). CL_FueledM_pure (CL_Expr_forallE ty (CL_Expr_abstract1 bt d 0))))
              r /\
            CL_Expr_WScoped d r))
Proof
  rpt strip_tac >> irule sim_relEC_triple >>
  irule CL_Cached_inferLamsC_tail_sim >> simp [CL_Cached_RelC_def]
QED

Triviality guard_rows_fueled_ok:
  (!d e. CL_FueledM_ok (inf d e)) /\ (!d e. CL_FueledM_ok (wh d e)) ==>
  !rows. CL_FueledM_ok (CL_checkGuardRows_FueledM inf wh guardSort rows)
Proof
  strip_tac >> Induct_on `rows`
  >- simp [CL_checkGuardRows_FueledM_def, CL_FueledM_ok_pure] >>
  rpt strip_tac >> rename1 `CL_FueledM_ok (CL_checkGuardRows_FueledM _ _ _ (hd::rows))` >>
  PairCases_on `hd` >> simp [CL_checkGuardRows_FueledM_def] >>
  irule CL_FueledM_ok_bind >> simp [] >> qx_gen_tac `ty` >>
  irule CL_FueledM_ok_bind >> simp [] >> qx_gen_tac `w` >>
  Cases_on `w` >> simp [CL_FueledM_ok_throw] >>
  IF_CASES_TAC >> simp [] >> irule CL_FueledM_ok_bind >> simp [CL_FueledM_ok_throw]
QED

Triviality guard_rows_fueled_runs_cons:
  (!d e. CL_FueledM_ok (inf d e)) /\ (!d e. CL_FueledM_ok (wh d e)) /\
  CL_Cached_Runs (inf d dom) t /\ CL_Cached_Runs (wh d t) (CL_Expr_sort u) /\
  CL_Level_zeroWhereZero guardSort u /\
  CL_Cached_Runs (CL_checkGuardRows_FueledM inf wh guardSort rest) v ==>
  CL_Cached_Runs (CL_checkGuardRows_FueledM inf wh guardSort ((d,dom)::rest)) v
Proof
  simp [CL_Cached_Runs_def, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `inf d dom fi = CL_Except_ok t` >>
  rename1 `wh d t fw = CL_Except_ok (CL_Expr_sort u)` >>
  rename1 `CL_checkGuardRows_FueledM inf wh guardSort rest fr = CL_Except_ok v` >>
  `CL_FueledM_ok (CL_checkGuardRows_FueledM inf wh guardSort rest)` by
    (irule guard_rows_fueled_ok >> simp []) >>
  qabbrev_tac `ff = fi + fw + fr` >>
  `fi <= ff /\ fw <= ff /\ fr <= ff` by
    (simp [Abbr `ff`] >> intLib.ARITH_TAC) >>
  `inf d dom ff = CL_Except_ok t` by
    (qpat_x_assum `!d e. CL_FueledM_ok (inf d e)` (qspecl_then [`d`, `dom`]
      (qspecl_then [`fi`, `ff`, `t`] mp_tac o REWRITE_RULE [CL_FueledM_ok_def])) >> simp []) >>
  `wh d t ff = CL_Except_ok (CL_Expr_sort u)` by
    (qpat_x_assum `!d e. CL_FueledM_ok (wh d e)` (qspecl_then [`d`, `t`]
      (qspecl_then [`fw`, `ff`, `CL_Expr_sort u`] mp_tac o REWRITE_RULE [CL_FueledM_ok_def])) >> simp []) >>
  `CL_checkGuardRows_FueledM inf wh guardSort rest ff = CL_Except_ok v` by
    (qpat_x_assum `CL_FueledM_ok (CL_checkGuardRows_FueledM _ _ _ _)`
      (qspecl_then [`fr`, `ff`, `v`] mp_tac o REWRITE_RULE [CL_FueledM_ok_def]) >> simp []) >>
  qexists_tac `ff` >>
  simp [CL_checkGuardRows_FueledM_def, CL_FueledM_bind_def, CL_Except_bind_simps]
QED

val triple_as_run = CONV_RULE (DEPTH_CONV BETA_CONV) o REWRITE_RULE [CL_Triple_CheckCM_run];

(* Lean: ConLeche.Cached.checkGuardRowsC_spec  Verify_Cached_DiscC4.lean:895 *)
Theorem CL_Cached_checkGuardRowsC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(guardSort:CL_Level) (rows:(num # CL_Expr) list) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_GuardRowsWS rows ==>
       CL_Triple_CheckCM (CL_Cached_checkGuardRowsI mode (CL_mkFEnv env) eager f guardSort rows)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs
              (CL_checkGuardRows_FueledM (CL_fueledFns mode eager env).inferIO
                 (CL_fueledFns mode eager env).whnf
                 guardSort
                 rows)
              v))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `rows`
  >- simp [CL_Triple_CheckCM_run, Once CL_Cached_checkGuardRowsI_def,
           CL_StateT_pure_apply, CL_checkGuardRows_FueledM_def, CL_Cached_Runs_pure_eq] >>
  rpt strip_tac >> rename1 `CL_GuardRowsWS (h::rows)` >> PairCases_on `h` >>
  `CL_Expr_WScoped h0 h1 /\ CL_GuardRowsWS rows` by
    metis_tac [CL_GuardRowsWS_head, CL_GuardRowsWS_tail] >>
  simp [CL_Triple_CheckCM_run, Once CL_Cached_checkGuardRowsI_def,
        CL_StateT_bind_ok, PULL_EXISTS] >>
  rpt strip_tac >>
  drule_all_then strip_assume_tac (triple_as_run CL_Cached_SSimC_inferIO_spec) >>
  drule_all_then strip_assume_tac (triple_as_run CL_Cached_SSimC_whnf_spec) >>
  Cases_on `w` >> gvs [CL_StateT_bind_ok, CL_StateT_throw_apply] >>
  qpat_x_assum `(if _ then _ else _) _ = _` mp_tac >>
  IF_CASES_TAC >> gvs [CL_StateT_bind_ok, CL_StateT_throw_apply] >> strip_tac >>
  qpat_x_assum `!s. CL_Cached_CSOK _ _ _ s ==> _`
    (qspec_then `s1'` (drule_all_then strip_assume_tac o triple_as_run)) >>
  simp [] >> irule guard_rows_fueled_runs_cons >>
  `!d e. CL_FueledM_ok ((CL_fueledFns mode eager env).inferIO d e)` by
    (simp [CL_FueledM_ok_def, CL_fueledFns_def] >> metis_tac [CL_inferTypeIO_mono]) >>
  `!d e. CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d e)` by
    (simp [CL_FueledM_ok_def, CL_fueledFns_def] >> metis_tac [CL_whnf_mono]) >>
  metis_tac []
QED

(* Lean: ConLeche.Cached.projGuardSortC_spec  Verify_Cached_DiscC4.lean:917 *)
Theorem CL_Cached_projGuardSortC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(cvT:CL_ConstantVal) (caps:CL_IndCaps) (us:CL_Level list) (s0:CL_Cached_CState).
       ~CL_Expr_hasFvar cvT.type ==>
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Triple_CheckCM (CL_Cached_projGuardSortI mode (CL_mkFEnv env) eager f cvT caps us)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Level option) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_projGuardSort_FueledM (CL_fueledFns mode eager env).whnf cvT caps us) v))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  simp [CL_Triple_CheckCM_run, Once CL_Cached_projGuardSortI_def,
        CL_projGuardSort_FueledM_def] >>
  Cases_on `CL_formerResSort cvT.type` >> simp [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  simp [CL_Cached_instLevelParamsM_def, CL_Expr_instLevelParams_spec,
        CL_StateT_pure_apply, CL_StateT_bind_ok, PULL_EXISTS] >> rpt strip_tac >>
  `CL_Expr_WScoped 0 (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type)` by
    (irule CL_Expr_WScoped_of_not_hasFvar >> simp [CL_Expr_hasFvar_instantiateLevelParams]) >>
  drule_all_then strip_assume_tac (triple_as_run CL_Cached_formerSortLoopC_spec) >>
  rename1 `CL_Cached_formerSortLoopI _ _ _ _ _ _ _ _ = CL_Except_ok (o1,s1)` >>
  Cases_on `o1` >> gvs [CL_StateT_pure_apply, CL_StateT_throw_apply] >>
  qpat_x_assum `CL_Cached_Runs _ _`
    (qx_choose_then `ff` assume_tac o REWRITE_RULE [CL_Cached_Runs_def]) >>
  simp [CL_Cached_Runs_def] >> qexists_tac `ff` >>
  simp [CL_FueledM_bind_def, CL_Except_bind_simps, CL_FueledM_pure_def]
QED
