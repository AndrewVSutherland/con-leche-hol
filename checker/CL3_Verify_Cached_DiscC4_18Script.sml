Theory CL3_Verify_Cached_DiscC4_18
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Cached_CoreC CLT3_Kernel_Core CLT3_Kernel_Env CLT_Kernel_Env CLT_Verify_Shift CLT_Kernel_ExprOps
  CLT_Verify_EnvWF CLT3_Cached_StateC CLT3_Kernel_Error CLT3_Kernel_FEnv CL_Verify_InferLemmas_2
  CL3_Verify_Mono_3 CLT_Kernel_CoreDefs CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4
  CL3_Verify_Fueled_5 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3
  CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7
  CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11
  CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15
  CL3_Verify_BetaSpine_16 CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18 CL3_Verify_BetaSpine_19
  CL3_Verify_BetaSpine_20 CL3_Verify_BetaSpine_21 CL3_Verify_BetaSpine_22 CL3_Verify_BetaSpine_23
  CL3_Verify_BetaSpine_24 CL3_Verify_BetaSpine_25 CL3_Verify_BetaSpine_26 CL3_Verify_BetaSpine_27
  CL3_Verify_BetaSpine_28 CL3_Verify_BetaSpine_29 CL3_Verify_BetaSpine_30 CL3_Verify_BetaSpine_31
  CL3_Verify_BetaSpine_32 CL3_Verify_BetaSpine_33 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2
  CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5 CL3_Verify_Cached_DiscC1_6
  CL3_Verify_Cached_DiscC1_7 CL3_Verify_Cached_DiscC1_8 CL3_Verify_Cached_DiscC4_1 CL3_Verify_Cached_DiscC4_2
  CL3_Verify_Cached_DiscC4_3 CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6 CL3_Verify_Cached_DiscC4_7
  CL3_Verify_Cached_DiscC4_9 CL3_Verify_Cached_DiscC4_10 CL3_Verify_Cached_DiscC4_11
  CL3_Verify_Cached_DiscC4_12 CL3_Verify_Cached_DiscC4_13 CL3_Verify_Cached_DiscC4_14
  CL3_Verify_Cached_DiscC4_15 CL3_Verify_Cached_DiscC4_16 CL3_Verify_Cached_DiscC4_17
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.PendOK.push  Verify_Cached_DiscC4.lean:635 *)
Theorem CL_Cached_PendOK_push:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (b:bool) (c:bool) (d:num) (pend:CL_Expr list) (e:CL_Expr) (e':CL_Expr).
    CL_Cached_PendOK mode eager env c d pend e ==>
    CL_Expr_WScoped d e ==>
    CL_Cached_Runs (CL_whnfCoreStepW_FueledM mode (CL_fueledFns mode eager env) env c d e)
      (CL_WhnfStep_cont e') ==>
    CL_Cached_PendOK mode eager env c d (CL_Cached_pushKey b e pend) e'
Proof
  rw [CL_Cached_pushKey_def] >>
  metis_tac [CL_Cached_PendOK_self, CL_Cached_PendOK_cont]
QED

(* Lean: ConLeche.Cached.PendOK.pushCheap  Verify_Cached_DiscC4.lean:649 *)
Theorem CL_Cached_PendOK_pushCheap:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (b:bool) (c:bool) (d:num) (pend:CL_Expr list) (e:CL_Expr) (e':CL_Expr).
    CL_Cached_PendOK mode eager env T d pend e ==>
    CL_Expr_WScoped d e ==>
    CL_Cached_Runs (CL_whnfCoreStepW_FueledM mode (CL_fueledFns mode eager env) env c d e)
      (CL_WhnfStep_cont e') ==>
    CL_Cached_PendOK mode eager env T d
      (CL_Cached_pushCheapKey (CL_Cached_whnfCoreCheapSafeC (CL_Expr_getAppFn e) e) b e pend)
      e'
Proof
  rw [CL_Cached_pushCheapKey_def, CL_Cached_pushKey_def] >>
  metis_tac [CL_Cached_PendOK_self, CL_Cached_PendOK_contCheap, CL_Cached_PendOK_nil]
QED

(* Lean: ConLeche.Cached.CSOK.chainStoredDone  Verify_Cached_DiscC4.lean:666 *)
Theorem CL_Cached_CSOK_chainStoredDone:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(b:bool) (c:bool) (s:CL_Cached_CState) (d:num) (pend:CL_Expr list) (pendC:CL_Expr list) (e:CL_Expr) (v:CL_Expr).
       CL_Cached_CSOK mode eager env s ==>
       ~c ==>
       CL_Cached_PendOK mode eager env c d pend e ==>
       CL_Cached_PendOK mode eager env T d pendC e ==>
       CL_Expr_WScoped d e ==>
       CL_Cached_Runs (CL_whnfCoreStepW_FueledM mode (CL_fueledFns mode eager env) env c d e)
         (CL_WhnfStep_done v) ==>
       CL_Cached_CSOK mode eager env
         (CL_Cached_storeChain s (CL_Cached_pushKey b e pend)
            (CL_Cached_pushCheapKey (CL_Cached_whnfCoreCheapSafeC (CL_Expr_getAppFn e) e) b e pendC)
            v))
Proof
  rpt strip_tac >> gvs [] >>
  `CL_Cached_PendOK mode eager env F d (CL_Cached_pushKey b e pend) e` by
    (rw [CL_Cached_pushKey_def] >> metis_tac [CL_Cached_PendOK_self]) >>
  drule_then assume_tac CL_Cached_Runs_whnfCore_of_done >>
  rw [CL_Cached_pushCheapKey_def]
  >- (`CL_Cached_PendOK mode eager env T d (CL_Cached_pushKey b e pendC) e` by
        (rw [CL_Cached_pushKey_def] >> metis_tac [CL_Cached_PendOK_self]) >>
      metis_tac [CL_Cached_CSOK_chainStored, CL_Cached_Runs_whnfCore_of_doneCheap]) >>
  metis_tac [CL_Cached_CSOK_chainStored_nil]
QED

Theorem disc18_store_apply:
  CL_Cached_storeChainI c p pc v s =
  CL_Except_ok ((), if c \/ NULL p then s else CL_Cached_storeChain s p pc v)
Proof
  rw [CL_Cached_storeChainI_def, CL_StateT_pure_apply, CL_StateT_modify_apply]
QED

Theorem disc18_lookup_apply:
  (if key then CL_Cached_whnfCoreLookupI c e else CL_StateT_pure NONE) s =
  CL_Except_ok
    ((if key then FLOOKUP (if c then s.whnfCoreCheapC else s.whnfCoreC) e else NONE),s)
Proof
  rw [CL_Cached_whnfCoreLookupI_def, CL_StateT_bind_apply, CL_StateT_get_apply,
      CL_StateT_pure_apply]
QED

(* Lean: ConLeche.Cached.whnfCoreLoopC_spec  Verify_Cached_DiscC4.lean:696 *)
Theorem CL_Cached_whnfCoreLoopC_spec:
  !(eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC CL_CheckMode_verified eager env f ==>
    CL_EnvWF env ==>
    (!(c:bool) (d:num) (n:num) (pend:CL_Expr list) (pendC:CL_Expr list) (i:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Cached_PendOK CL_CheckMode_verified eager env c d pend i ==>
       CL_Cached_PendOK CL_CheckMode_verified eager env T d pendC i ==>
       CL_Triple_CheckCM
         (CL_Cached_whnfCoreLoopI CL_CheckMode_verified (CL_mkFEnv env) eager f c d n pend pendC i)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified eager env s' /\
            CL_Cached_Runs ((CL_fueledFns CL_CheckMode_verified eager env).whnfCore c d i) v /\
            CL_Expr_WScoped d v))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> ntac 3 gen_tac >>
  Induct_on `n`
  >- simp [CL_Triple_CheckCM_run, Once CL_Cached_whnfCoreLoopI_def,
           CL_StateT_throw_apply] >>
  simp [CL_Triple_CheckCM_run, Once CL_Cached_whnfCoreLoopI_def] >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run]) >>
  rpt gen_tac >> ntac 4 disch_tac >> rpt gen_tac >>
  Cases_on `CL_Cached_whnfCoreEasy i` >> fs []
  >- (rpt (gen_tac ORELSE DISCH_THEN STRIP_ASSUME_TAC) >>
      gvs [CL_StateT_bind_ok, disc18_store_apply, CL_StateT_pure_apply] >>
      `CL_Cached_Runs ((CL_fueledFns CL_CheckMode_verified eager env).whnfCore c d i) i` by
        metis_tac [CL_Cached_Runs_whnfCore_easy] >>
      Cases_on `c` >> fs [] >> rw [] >>
      metis_tac [CL_Cached_CSOK_chainStored, CL_Cached_Runs_whnfCore_easy]) >>
  simp [Once CL_StateT_bind_ok, disc18_lookup_apply] >>
  Cases_on `if CL_Cached_whnfCoreKeyC (CL_Expr_getAppFn i) i then
              FLOOKUP (if c then s0.whnfCoreCheapC else s0.whnfCoreC) i else NONE`
  >- (simp [Once CL_StateT_bind_ok] >> rpt (gen_tac ORELSE DISCH_THEN STRIP_ASSUME_TAC) >>
      rename1 `CL_Cached_whnfCoreStepI _ _ _ _ _ _ _ _ _ = CL_Except_ok (step, st)` >>
      drule_all (MP_CANON (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run]
        CL_Cached_whnfCoreStepC_spec)) >>
      Cases_on `step` >> simp [CL_Cached_StepWS_def] >> strip_tac
      >- (drule_then assume_tac CL_Cached_Runs_whnfCore_of_done >>
          gvs [CL_StateT_bind_ok, disc18_store_apply, CL_StateT_pure_apply] >>
          Cases_on `c` >> fs [] >> rw [] >>
          metis_tac [CL_Cached_CSOK_chainStoredDone]) >>
      fs [] >> rename1 `CL_WhnfStep_cont j` >>
      `CL_Cached_CSOK CL_CheckMode_verified eager env s' /\
       CL_Cached_Runs ((CL_fueledFns CL_CheckMode_verified eager env).whnfCore c d j) v /\
       CL_Expr_WScoped d v` by
        (qpat_x_assum `!p pc j st. _` (qspecl_then
            [`CL_Cached_pushKey (~c /\ CL_Cached_whnfCoreKeyC (CL_Expr_getAppFn i) i) i pend`,
             `CL_Cached_pushCheapKey (CL_Cached_whnfCoreCheapSafeC (CL_Expr_getAppFn i) i)
                (~c /\ CL_Cached_whnfCoreKeyC (CL_Expr_getAppFn i) i) i pendC`,
             `j`, `st`] mp_tac) >>
         simp [] >> metis_tac [CL_Cached_PendOK_push, CL_Cached_PendOK_pushCheap]) >>
      metis_tac [CL_Cached_Runs_whnfCore_of_cont]) >>
  rpt (gen_tac ORELSE DISCH_THEN STRIP_ASSUME_TAC) >>
  gvs [CL_StateT_bind_ok, disc18_store_apply, CL_StateT_pure_apply] >>
  Cases_on `CL_Cached_whnfCoreKeyC (CL_Expr_getAppFn i) i` >> fs [] >>
  Cases_on `c` >> fs []
  >- metis_tac [CL_Cached_CSOK_whnfCoreCheap_hit, CL_Cached_CSOK_whnfCoreCheap_hit_ws] >>
  drule_all_then assume_tac (MP_CANON CL_Cached_CSOK_whnfCore_hit) >>
  rw [] >> metis_tac [CL_Cached_CSOK_chainStored_nil, CL_Cached_CSOK_whnfCore_hit_ws]
QED

(* Lean: ConLeche.Cached.whnfCoreBodyC_spec  Verify_Cached_DiscC4.lean:723 *)
Theorem CL_Cached_whnfCoreBodyC_spec:
  !(eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC CL_CheckMode_verified eager env f ==>
    CL_EnvWF env ==>
    (!(c:bool).
       CL_Cached_BodySpec CL_CheckMode_verified eager env
         (CL_Cached_whnfCoreBodyI CL_CheckMode_verified (CL_mkFEnv env) eager f c)
         (\(d:num) (i:CL_Expr). (CL_fueledFns CL_CheckMode_verified eager env).whnfCore c d i))
Proof
  rw [CL_Cached_BodySpec_def, Once CL_Cached_whnfCoreBodyI_def] >>
  irule (MP_CANON CL_Cached_whnfCoreLoopC_spec) >>
  simp [CL_Cached_PendOK_nil]
QED

Theorem disc18_whnfCore_ok:
  CL_FueledM_ok ((CL_fueledFns mode eager env).whnfCore c d i)
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >> metis_tac [CL_whnfCore_mono]
QED

Theorem disc18_whnf_ok:
  CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d i)
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >> metis_tac [CL_whnf_mono]
QED

Theorem disc18_reduceNat_ok:
  CL_FueledM_ok (CL_reduceNat_FueledM (CL_fueledFns mode eager env) env d i)
Proof
  Cases_on `i` >> simp [CL_reduceNat_FueledM_def, CL_FueledM_ok_pure] >>
  rename1 `CL_Expr_app funn arg` >> Cases_on `funn` >>
  simp [CL_reduceNat_FueledM_def, CL_FueledM_ok_pure]
  >- (rename1 `CL_Expr_const name ls` >> Cases_on `ls` >>
      simp [CL_reduceNat_FueledM_def, CL_FueledM_ok_pure] >>
      IF_CASES_TAC >> simp [CL_FueledM_ok_pure] >>
      irule CL_FueledM_ok_bind >> simp [disc18_whnf_ok] >>
      gen_tac >> BasicProvers.TOP_CASE_TAC >> simp [CL_FueledM_ok_pure]) >>
  rename1 `CL_Expr_app (CL_Expr_app fnn aa) bb` >> Cases_on `fnn` >>
  simp [CL_reduceNat_FueledM_def, CL_FueledM_ok_pure] >>
  rename1 `CL_Expr_const name ls` >> Cases_on `ls` >>
  simp [CL_reduceNat_FueledM_def, CL_FueledM_ok_pure] >>
  IF_CASES_TAC >> simp [CL_FueledM_ok_pure] >>
  irule CL_FueledM_ok_bind >> simp [disc18_whnf_ok] >>
  gen_tac >> BasicProvers.TOP_CASE_TAC >> simp [CL_FueledM_ok_pure] >>
  irule CL_FueledM_ok_bind >> simp [disc18_whnf_ok] >>
  gen_tac >> BasicProvers.TOP_CASE_TAC >> simp [CL_FueledM_ok_pure]
QED

Theorem disc18_loop_ok:
  !n i. CL_FueledM_ok (CL_whnfLoop_FueledM (CL_fueledFns mode eager env) env d n i)
Proof
  Induct >> simp [CL_whnfLoop_FueledM_def, CL_FueledM_ok_throw] >>
  gen_tac >> REWRITE_TAC [CL_whnfStep_FueledM_def] >>
  irule CL_FueledM_ok_bind >> simp [disc18_whnfCore_ok] >>
  gen_tac >> irule CL_FueledM_ok_bind >> simp [disc18_reduceNat_ok] >>
  Cases >> simp [] >> (IF_CASES_TAC ORELSE BasicProvers.TOP_CASE_TAC) >> simp [CL_FueledM_ok_pure]
QED

Theorem disc18_loop_run_step:
  CL_Cached_Runs ((CL_fueledFns mode eager env).whnfCore F d i) i1 /\
  CL_Cached_Runs (CL_reduceNat_FueledM (CL_fueledFns mode eager env) env d i1) r /\
  CL_Cached_Runs
    (case r of
       SOME i2 => if CL_Expr_isLit i2 then CL_FueledM_pure i2
                  else CL_whnfLoop_FueledM (CL_fueledFns mode eager env) env d n i2
     | NONE => case CL_unfoldDefinition env i1 of
                 SOME i2 => CL_whnfLoop_FueledM (CL_fueledFns mode eager env) env d n i2
               | NONE => CL_FueledM_pure i1) v ==>
  CL_Cached_Runs (CL_whnfLoop_FueledM (CL_fueledFns mode eager env) env d (SUC n) i) v
Proof
  REWRITE_TAC [CL_whnfLoop_FueledM_def, CL_whnfStep_FueledM_def] >> strip_tac >>
  `!x oo. CL_FueledM_ok
     (case oo of
        SOME i2 => if CL_Expr_isLit i2 then CL_FueledM_pure i2
                   else CL_whnfLoop_FueledM (CL_fueledFns mode eager env) env d n i2
      | NONE => case CL_unfoldDefinition env x of
                  SOME i2 => CL_whnfLoop_FueledM (CL_fueledFns mode eager env) env d n i2
                | NONE => CL_FueledM_pure x)` by
    (gen_tac >> Cases >> simp [] >> (IF_CASES_TAC ORELSE BasicProvers.TOP_CASE_TAC) >>
     simp [CL_FueledM_ok_pure, disc18_loop_ok]) >>
  `!x. CL_FueledM_ok
     (CL_FueledM_bind (CL_reduceNat_FueledM (CL_fueledFns mode eager env) env d x)
        (\oo. case oo of
           SOME i2 => if CL_Expr_isLit i2 then CL_FueledM_pure i2
                      else CL_whnfLoop_FueledM (CL_fueledFns mode eager env) env d n i2
         | NONE => case CL_unfoldDefinition env x of
                     SOME i2 => CL_whnfLoop_FueledM (CL_fueledFns mode eager env) env d n i2
                   | NONE => CL_FueledM_pure x))` by
    (gen_tac >> irule CL_FueledM_ok_bind >> simp [disc18_reduceNat_ok]) >>
  irule CL_Cached_Runs_bind >> simp [disc18_whnfCore_ok] >>
  qexists_tac `i1` >> simp [] >>
  irule CL_Cached_Runs_bind >> simp [disc18_reduceNat_ok] >>
  qexists_tac `r` >> simp []
QED

(* Lean: ConLeche.Cached.whnfLoopC_spec  Verify_Cached_DiscC4.lean:739 *)
Theorem CL_Cached_whnfLoopC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (n:num) (i:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM (CL_Cached_whnfLoopI mode (CL_mkFEnv env) eager f d n i)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_whnfLoop_FueledM (CL_fueledFns mode eager env) env d n i) v /\
            CL_Expr_WScoped d v))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >>
  Induct_on `n`
  >- simp [CL_Triple_CheckCM_run, Once CL_Cached_whnfLoopI_def, CL_StateT_throw_apply] >>
  simp [CL_Triple_CheckCM_run, Once CL_Cached_whnfLoopI_def, Once CL_StateT_bind_ok] >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run]) >>
  rpt (gen_tac ORELSE DISCH_THEN STRIP_ASSUME_TAC) >>
  drule_all (MP_CANON (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run]
    CL_Cached_SSimC_whnfCore_spec)) >> strip_tac >>
  qpat_x_assum `CL_StateT_bind _ _ _ = _` mp_tac >>
  simp [Once CL_StateT_bind_ok] >> strip_tac >>
  drule_all (MP_CANON (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run]
    CL_Cached_reduceNatC_spec)) >> strip_tac >>
  `CL_Cached_Runs
    (case r of
       SOME i2 => if CL_Expr_isLit i2 then CL_FueledM_pure i2
                  else CL_whnfLoop_FueledM (CL_fueledFns mode eager env) env d n i2
     | NONE => case CL_unfoldDefinition env e1 of
                 SOME i2 => CL_whnfLoop_FueledM (CL_fueledFns mode eager env) env d n i2
               | NONE => CL_FueledM_pure e1) v /\ CL_Cached_CSOK mode eager env s' /\
    CL_Expr_WScoped d v` by
    (Cases_on `r` >> fs [CL_Cached_OptWS_def]
     >- (qpat_x_assum `CL_StateT_bind _ _ _ = _` mp_tac >>
         simp [Once CL_StateT_bind_ok] >> strip_tac >>
         drule_all (MP_CANON (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run]
           CL_Cached_unfoldDefinitionC_spec)) >> strip_tac >>
         Cases_on `CL_unfoldDefinition env e1` >>
         gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
         metis_tac [CL_unfoldDefinition_WScoped]) >>
     rename1 `CL_Expr_isLit e2` >> Cases_on `CL_Expr_isLit e2` >>
     gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >> metis_tac []) >>
  metis_tac [disc18_loop_run_step]
QED

(* Lean: ConLeche.Cached.whnfBodyC_spec  Verify_Cached_DiscC4.lean:756 *)
Theorem CL_Cached_whnfBodyC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    CL_Cached_BodySpec mode eager env (CL_Cached_whnfBodyI mode (CL_mkFEnv env) eager f)
      (CL_whnfBody_FueledM (CL_fueledFns mode eager env) env)
Proof
  rw [CL_Cached_BodySpec_def, Once CL_Cached_whnfBodyI_def, CL_whnfBody_FueledM_def] >>
  metis_tac [CL_Cached_whnfLoopC_spec]
QED

(* Lean: ConLeche.Cached.ensureSortIOC_spec  Verify_Cached_DiscC4.lean:776 *)
Theorem CL_Cached_ensureSortIOC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (i:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM (CL_Cached_ensureSortI mode (CL_mkFEnv env) eager f d i)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Level) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs
              (CL_ensureSort_FueledM (CL_CoreFns_ioView_FueledM (CL_fueledFns mode eager env)) env d i)
              v))
Proof
  mp_tac CL_Cached_ensureSortC_spec >>
  simp [CL_ensureSort_FueledM_def, CL_CoreFns_ioView_FueledM_def]
QED
