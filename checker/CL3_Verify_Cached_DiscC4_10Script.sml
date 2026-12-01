Theory CL3_Verify_Cached_DiscC4_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Cached_CoreC CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Core
  CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Kernel_ExprOps CL_Verify_InferLemmas_1 CLT_Verify_EnvWF CLT_Verify_Shift
  CLT3_Cached_StateC CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4
  CL3_Verify_Fueled_5 CL3_Verify_Cached_DiscC3_1 CL3_Verify_Cached_DiscC3_2 CL3_Verify_Cached_DiscC3_3
  CL3_Verify_Cached_DiscC3_4 CL3_Verify_Cached_DiscC3_5 CL3_Verify_Cached_DiscC3_6 CL3_Verify_Cached_DiscC3_7
  CL3_Verify_Cached_DiscC3_8 CL3_Verify_Cached_DiscC3_9 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_EnvBound_1
  CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4
  CL3_Verify_Cached_DiscC1_5 CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7 CL3_Verify_Cached_DiscC1_8
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2
  CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6
  CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10
  CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14
  CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16 CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18
  CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20 CL3_Verify_BetaSpine_21 CL3_Verify_BetaSpine_22
  CL3_Verify_BetaSpine_23 CL3_Verify_BetaSpine_24 CL3_Verify_BetaSpine_25 CL3_Verify_BetaSpine_26
  CL3_Verify_BetaSpine_27 CL3_Verify_BetaSpine_28 CL3_Verify_BetaSpine_29 CL3_Verify_BetaSpine_30
  CL3_Verify_BetaSpine_31 CL3_Verify_BetaSpine_32 CL3_Verify_BetaSpine_33 CL3_Verify_Cached_SimCEff_1
  CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4 CL3_Verify_Cached_SimCEff_5
  CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_8 CL3_Verify_Cached_SimCEff_9
  CL3_Verify_Cached_SimCEff_10 CL3_Verify_Cached_SimCEff_11 CL3_Verify_Cached_SimCEff_12
  CL3_Verify_Cached_SimCEff_13 CL3_Verify_Cached_SimCEff_14 CL3_Verify_Cached_SimCEff_15
  CL3_Verify_Cached_SimCEff_16 CL3_Verify_Cached_SimCEff_17 CL3_Verify_Cached_SimCEff_18
  CL3_Verify_Cached_SimCEff_19 CL3_Verify_Cached_DiscC4_1 CL3_Verify_Cached_DiscC4_2 CL3_Verify_Cached_DiscC4_3
  CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6 CL3_Verify_Cached_DiscC4_7 CL3_Verify_Cached_DiscC4_9
  CLT3_Prelude CL3_Verify_Mono_2 CL3_Verify_Mono_3 CL3_Verify_PairM_1 CL3_Verify_Cached_OpsC_8 CL_Kernel_ExprOps_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem discC4_runs_bind_left:
  !m a k b. CL_FueledM_ok m /\ CL_Cached_Runs m a /\ CL_Cached_Runs (k a) b /\
  CL_FueledM_ok (k a) ==> CL_Cached_Runs (CL_FueledM_bind m k) b
Proof
  rw [CL_Cached_Runs_def, CL_FueledM_ok_def, CL_FueledM_bind_def,
      CL_Except_bind_ok] >>
  qexists_tac `MAX FF FF'` >> qexists_tac `a` >>
  `FF <= MAX FF FF' /\ FF' <= MAX FF FF'`
    by (simp [MAX_DEF] >> decide_tac) >> metis_tac []
QED

Theorem discC4_fueled_whnfCore_ok:
  CL_FueledM_ok ((CL_fueledFns mode eager env).whnfCore c d h)
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >> metis_tac [CL_whnfCore_mono]
QED

Theorem discC4_iotaRec_ok:
  CL_FueledM_ok (CL_iotaRec_FueledM mode (CL_fueledFns mode eager env) env d e)
Proof
  simp [CL_FueledM_ok_def, CL_iotaRec_atF] >> metis_tac [CL_iotaRec_mono]
QED

Theorem discC4_whnfStuckTail_ok:
  CL_FueledM_ok (CL_Cached_whnfStuckTail h l k oopt)
Proof
  Cases_on `oopt` >> simp [CL_Cached_whnfStuckTail_def, CL_FueledM_ok_pure]
QED

Theorem discC4_whnfApp_stuck_ok:
  CL_Cached_isStuckHeadC h ==>
  CL_FueledM_ok (CL_whnfAppW_FueledM CL_CheckMode_verified
    (CL_fueledFns CL_CheckMode_verified eager env) env d h l)
Proof
  strip_tac >> simp [CL_Cached_whnfAppW_stuck] >>
  Cases_on `CL_Cached_iotaTarget env h` >> simp [CL_FueledM_ok_pure] >>
  IF_CASES_TAC >> simp [CL_FueledM_ok_pure] >>
  irule CL_FueledM_ok_bind >> simp [discC4_iotaRec_ok, discC4_whnfStuckTail_ok]
QED

(* Lean: ConLeche.Cached.whnfStuckC_spec  Verify_Cached_DiscC4.lean:394 *)
Theorem CL_Cached_whnfStuckC_spec:
  !(eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC CL_CheckMode_verified eager env f ==>
    CL_EnvWF env ==>
    (!(c:bool) (d:num) (i:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Cached_isStuckHeadC (CL_Expr_getAppFn i) ==>
       CL_Triple_CheckCM
         (CL_Cached_whnfStuckI CL_CheckMode_verified (CL_mkFEnv env) eager f d (CL_Expr_getAppFn i) i)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_WhnfStep) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified eager env s' /\
            CL_Cached_Runs
              (CL_FueledM_bind
                 ((CL_fueledFns CL_CheckMode_verified eager env).whnfCore c d (CL_Expr_getAppFn i))
                 (\(v1:CL_Expr).
                    CL_whnfAppW_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env)
                      env
                      d
                      v1
                      (CL_Expr_getAppArgs i)))
              v /\
            CL_Cached_StepWS d v))
Proof
  simp [CL_Triple_CheckCM_run] >> rpt (GEN_TAC ORELSE DISCH_TAC) >>
  `CL_Cached_Runs
      ((CL_fueledFns CL_CheckMode_verified eager env).whnfCore c d (CL_Expr_getAppFn i))
      (CL_Expr_getAppFn i)` by simp [CL_Cached_Runs_whnfCore_stuckHead] >>
  `CL_Cached_AllWS d (CL_Expr_getAppArgs i)` by simp [CL_Cached_allWS_getAppArgs] >>
  `CL_Expr_mkAppN (CL_Expr_getAppFn i) (CL_Expr_getAppArgs i) = i`
    by simp [CL_Expr_mkAppN_getApp] >>
  `CL_Cached_Runs (CL_whnfAppW_FueledM CL_CheckMode_verified
     (CL_fueledFns CL_CheckMode_verified eager env) env d (CL_Expr_getAppFn i)
     (CL_Expr_getAppArgs i)) v /\
   CL_Cached_CSOK CL_CheckMode_verified eager env s' /\ CL_Cached_StepWS d v` suffices_by
     (strip_tac >> simp [] >>
      qspecl_then
        [`(CL_fueledFns CL_CheckMode_verified eager env).whnfCore c d (CL_Expr_getAppFn i)`,
         `CL_Expr_getAppFn i`,
         `\x. CL_whnfAppW_FueledM CL_CheckMode_verified
             (CL_fueledFns CL_CheckMode_verified eager env) env d x (CL_Expr_getAppArgs i)`,
         `v`] irule discC4_runs_bind_left >>
      simp [discC4_fueled_whnfCore_ok, discC4_whnfApp_stuck_ok]) >>
  qpat_x_assum `CL_Cached_whnfStuckI _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp [Once CL_Cached_whnfStuckI_def, CL_Cached_whnfAppW_stuck,
    CL_Cached_mkFEnv_find_fun, CL_Cached_iotaNumArgs_eq_length,
    CL_Cached_getAppArgsArr_toList] >>
  Cases_on `CL_Expr_getAppFn i` >>
  simp [CL_Cached_iotaTarget_def, CL_StateT_pure_apply,
    CL_Cached_Runs_pure, CL_Cached_StepWS_def] >>
  TRY (DISCH_THEN STRIP_ASSUME_TAC >> gvs [CL_Cached_StepWS_def] >> NO_TAC) >>
  rename1 `CL_Cached_isStuckHeadC (CL_Expr_const cn us)` >>
  Cases_on `CL_Env_findQ env cn` >>
  simp [CL_StateT_pure_apply, CL_Cached_Runs_pure, CL_Cached_StepWS_def] >>
  TRY (DISCH_THEN STRIP_ASSUME_TAC >> gvs [CL_Cached_StepWS_def] >> NO_TAC) >>
  rename1 `CL_Env_findQ env cn = SOME ci` >> Cases_on `ci` >>
  simp [CL_StateT_pure_apply, CL_Cached_Runs_pure, CL_Cached_StepWS_def] >>
  TRY (DISCH_THEN STRIP_ASSUME_TAC >> gvs [CL_Cached_StepWS_def] >> NO_TAC) >>
  rename1 `CL_Env_findQ env cn = SOME (CL_ConstantInfo_recInfo cv mi rp isk rules)` >>
  Cases_on `LENGTH us = LENGTH cv.levelParams` >>
  simp [CL_StateT_pure_apply, CL_Cached_Runs_pure, CL_Cached_StepWS_def] >>
  TRY (DISCH_THEN STRIP_ASSUME_TAC >> gvs [CL_Cached_StepWS_def] >> NO_TAC) >>
  Cases_on `mi + 1 <= LENGTH (CL_Expr_getAppArgs i)` >>
  simp [CL_StateT_pure_apply, CL_Cached_Runs_pure, CL_Cached_StepWS_def,
    CL_StateT_bind_ok] >>
  TRY (DISCH_THEN STRIP_ASSUME_TAC >> gvs [CL_Cached_StepWS_def] >> NO_TAC) >>
  strip_tac >>
  drule_then (drule_then (qspecl_then
      [`d`,`cn`,`us`,`cv`,`mi`,`rp`,`isk`,`rules`,`CL_Expr_getAppArgs i`,`s0`] mp_tac))
    CL_Cached_iotaRecC_spec >>
  simp [CL_Triple_CheckCM_run] >>
  DISCH_THEN STRIP_ASSUME_TAC >>
  rename1 `CL_Cached_OptWS d r` >> Cases_on `r` >> gvs [CL_StateT_pure_apply, CL_Cached_OptWS_def,
    CL_Cached_whnfStuckTail_def, CL_Cached_StepWS_def, CL_Cached_mkAppRange_eq,
    TAKE_LENGTH_ID] >>
  simp [CL_Cached_wscoped_mkAppN, CL_Cached_AllWS_drop] >>
  qpat_x_assum `CL_Cached_Runs (CL_iotaRec_FueledM _ _ _ _ _) _` mp_tac >>
  simp [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_Except_bind_ok] >>
  DISCH_THEN (Q.X_CHOOSE_THEN `fuel` ASSUME_TAC) >>
  qexists_tac `fuel` >>
  FIRST [qexists_tac `NONE` >> simp [CL_Cached_whnfStuckTail_def, CL_FueledM_pure_def] >> NO_TAC,
         qexists_tac `SOME x` >> simp [CL_Cached_whnfStuckTail_def, CL_FueledM_pure_def]]
QED

Theorem discC4_fueled_ok6:
  (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok ((CL_fueledFns mode eager env).whnfCore a0 a1 a2)) /\
  (!(a0:num) (a1:CL_Expr). CL_FueledM_ok ((CL_fueledFns mode eager env).whnf a0 a1)) /\
  (!(a0:num) (a1:CL_Expr). CL_FueledM_ok ((CL_fueledFns mode eager env).infer a0 a1)) /\
  (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok ((CL_fueledFns mode eager env).defeq a0 a1 a2)) /\
  (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok ((CL_fueledFns mode eager env).defeqE a0 a1 a2)) /\
  (!(a0:num) (a1:CL_Expr). CL_FueledM_ok ((CL_fueledFns mode eager env).inferIO a0 a1))
Proof
  let
    fun from_bound th =
      rename1 `lo <= hi` >>
      qpat_assum `lo <= hi` (fn h =>
        irule (MATCH_MP (Q.SPECL [`mode`, `eager`, `env`, `lo`, `hi`] th) h)) >>
      first_assum ACCEPT_TAC
    (* defeqE is the fifth field of CL_FnsRel_PairM. *)
    val defeqE_mono =
      let val (vs, _) = strip_forall (concl CL_pureFns_mono)
          val rule = SPECL vs CL_pureFns_mono
          val fields = CONJUNCTS (REWRITE_RULE
            [CL_FnsRefines_def, CL_FnsRel_PairM_def] (UNDISCH rule))
      in GENL vs (DISCH (lhand (concl rule))
                  (SIMP_RULE (srw_ss()) [CL_PairM_ok_def] (List.nth (fields, 4))))
      end
  in
    rpt conj_tac >> simp [CL_fueledFns_def, CL_FueledM_ok_def] >> rpt strip_tac >>
    FIRST (map (fn th => from_bound th >> NO_TAC)
      [CL_whnfCore_mono, CL_whnf_mono, CL_inferTypeCore_mono,
       CL_isDefEqCore_mono, defeqE_mono, CL_inferTypeIO_mono])
  end
QED

Theorem discC4_betaPeelW_ok:
  !(rest:CL_Expr list) (t:CL_Expr) (acc:CL_Expr list).
    CL_FueledM_ok (CL_betaPeelW_FueledM mode (CL_fueledFns mode eager env) env d t acc rest)
Proof
  Induct >> rpt gen_tac >> simp [CL_betaPeelW_FueledM_def, CL_FueledM_ok_pure] >>
  Cases_on `t` >> simp [CL_FueledM_ok_pure]
QED

Theorem discC4_whnfAppW_ok:
  !(rest:CL_Expr list) (v:CL_Expr).
    CL_FueledM_ok (CL_whnfAppW_FueledM mode (CL_fueledFns mode eager env) env d v rest)
Proof
  Induct >> rpt gen_tac >> simp [CL_whnfAppW_FueledM_def, CL_FueledM_ok_pure] >>
  Cases_on `v` >> simp [discC4_betaPeelW_ok] >>
  irule CL_FueledM_ok_bind >> simp [discC4_iotaRec_ok] >> Cases >> simp [CL_FueledM_ok_pure]
QED

Theorem discC4_rev_take_succ:
  !(args:CL_Expr list) (j:num) (i:num). j <= i /\ i < LENGTH args ==>
    REVERSE (TAKE (i + 1 - j) (DROP j args)) = EL i args :: REVERSE (TAKE (i - j) (DROP j args))
Proof
  rpt strip_tac >>
  `i + 1 - j = (i - j) + 1` by decide_tac >> pop_assum SUBST1_TAC >>
  `i - j < LENGTH (DROP j args)` by simp [LENGTH_DROP] >>
  `EL (i - j) (DROP j args) = EL i args`
    by (`i - j + j < LENGTH args` by decide_tac >> simp [EL_DROP]) >>
  simp [TAKE_EL_SNOC, REVERSE_SNOC]
QED

Theorem discC4_betaPeelC_spec:
  !(n:num) (args:CL_Expr list) (j:num) (i:num) (t:CL_Expr) (s0:CL_Cached_CState).
    LENGTH args - i = n ==> j <= i ==>
    CL_Cached_CSOK mode eager env s0 ==>
    CL_Expr_WScoped d (CL_Expr_instantiateList t (REVERSE (TAKE (i - j) (DROP j args))) 0) ==>
    CL_Cached_AllWS d args ==>
    CL_Triple_CheckCM (CL_Cached_betaPeelI mode (CL_mkFEnv env) eager lv d t j args i)
      (\(s:CL_Cached_CState). s = s0)
      (\(v:CL_WhnfStep) (s':CL_Cached_CState).
         CL_Cached_CSOK mode eager env s' /\
         CL_Cached_Runs (CL_betaPeelW_FueledM mode (CL_fueledFns mode eager env) env d t
            (REVERSE (TAKE (i - j) (DROP j args))) (DROP i args)) v /\
         CL_Cached_StepWS d v)
Proof
  Induct_on `n` >> rpt gen_tac >> rpt strip_tac >>
  REWRITE_TAC [CL_Triple_CheckCM_run] >> BETA_TAC >> rpt (GEN_TAC ORELSE DISCH_TAC) >> gvs []
  >- (`~(i < LENGTH args)` by decide_tac >>
      qpat_x_assum `CL_Cached_betaPeelI _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
      simp [Once CL_Cached_betaPeelI_def, CL_StateT_bind_ok, CL_StateT_pure_apply] >>
      DISCH_TAC >> gvs [DROP_LENGTH_TOO_LONG, CL_betaPeelW_FueledM_def,
               CL_Expr_instantiateRevRange_spec, CL_Cached_Runs_pure, CL_Cached_StepWS_def]) >>
  sg `i < LENGTH args` >- decide_tac >>
  Cases_on `t` >>
  TRY (qpat_x_assum `CL_Cached_betaPeelI _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
       simp [Once CL_Cached_betaPeelI_def, CL_StateT_bind_ok, CL_StateT_pure_apply] >>
       DISCH_TAC >> gvs [] >>
       `DROP i args = EL i args :: DROP (i + 1) args` by simp [CL_Cached_toList_drop_of_lt] >>
       gvs [CL_betaPeelW_FueledM_def, CL_Expr_instantiateRevRange_spec, CL_Cached_Runs_pure,
            CL_Cached_StepWS_def, CL_Cached_mkAppRange_eq, TAKE_LENGTH_ID] >>
       qpat_x_assum `DROP i args = _` (fn th => REWRITE_TAC [GSYM th]) >>
       irule CL_Cached_wscoped_mkAppN >> simp [CL_Cached_AllWS_drop] >> NO_TAC) >>
  rename1 `CL_Expr_lam ty body` >>
  qpat_x_assum `CL_Cached_betaPeelI _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp [Once CL_Cached_betaPeelI_def] >> strip_tac >>
  first_x_assum (qspecl_then [`args`,`j`,`i+1`,`body`,`s0`] mp_tac) >>
  simp [CL_Triple_CheckCM_run, discC4_rev_take_succ] >>
  impl_tac >- (irule CL_Cached_wscoped_peel >> simp [] >> metis_tac [CL_Cached_AllWS_getElem]) >>
  strip_tac >>
  `DROP i args = EL i args :: DROP (i + 1) args` by simp [CL_Cached_toList_drop_of_lt] >>
  pop_assum SUBST1_TAC >> simp [CL_betaPeelW_FueledM_def]
QED

Theorem discC4_whnfAppI_nonlam:
  !mode env eager lv depth v args i.
  i < LENGTH args /\ (!ty b. v <> CL_Expr_lam ty b) ==>
  CL_Cached_whnfAppI mode (CL_mkFEnv env) eager lv depth v args i =
  case CL_Expr_getAppFn (CL_Expr_app v (EL i args)) of
    CL_Expr_const c us =>
      (case CL_Env_findQ env c of
         SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) =>
           if LENGTH (CL_Expr_getAppArgs (CL_Expr_app v (EL i args))) = mI + 1 /\
              LENGTH us = LENGTH cv.levelParams then
             CL_StateT_bind
               (CL_Cached_iotaRecI mode (CL_mkFEnv env) eager lv depth c us cv mI rP isK rules
                  (CL_Expr_getAppArgs (CL_Expr_app v (EL i args))))
               (\r. case r of
                      NONE => CL_Cached_whnfAppI mode (CL_mkFEnv env) eager lv depth
                                (CL_Expr_app v (EL i args)) args (i + 1)
                    | SOME e'' => CL_StateT_pure (CL_WhnfStep_cont
                                    (CL_Cached_mkAppRange e'' args (i + 1) (LENGTH args))))
           else CL_Cached_whnfAppI mode (CL_mkFEnv env) eager lv depth
                  (CL_Expr_app v (EL i args)) args (i + 1)
       | _ => CL_Cached_whnfAppI mode (CL_mkFEnv env) eager lv depth
                (CL_Expr_app v (EL i args)) args (i + 1))
  | _ => CL_Cached_whnfAppI mode (CL_mkFEnv env) eager lv depth
           (CL_Expr_app v (EL i args)) args (i + 1)
Proof
  rpt strip_tac >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_whnfAppI_def])) >>
  Cases_on `v` >> gvs [] >>
  simp [CL_StateT_bind_pure, CL_Cached_mkFEnv_find_fun, CL_Cached_iotaNumArgs_eq_length,
        CL_Cached_getAppArgsArr_toList]
QED

Theorem discC4_whnfAppI_noiota:
  !mode env eager lv depth v args i.
  i < LENGTH args /\ (!ty b. v <> CL_Expr_lam ty b) /\
  CL_Cached_iotaTarget env (CL_Expr_getAppFn (CL_Expr_app v (EL i args))) <>
    SOME (LENGTH (CL_Expr_getAppArgs (CL_Expr_app v (EL i args)))) ==>
  CL_Cached_whnfAppI mode (CL_mkFEnv env) eager lv depth v args i =
  CL_Cached_whnfAppI mode (CL_mkFEnv env) eager lv depth (CL_Expr_app v (EL i args)) args (i + 1)
Proof
  rpt strip_tac >>
  qspecl_then [`mode`,`env`,`eager`,`lv`,`depth`,`v`,`args`,`i`] mp_tac discC4_whnfAppI_nonlam >>
  simp [] >> disch_then kall_tac >>
  Cases_on `CL_Expr_getAppFn (CL_Expr_app v (EL i args))` >> gvs [CL_Cached_iotaTarget_def] >>
  BasicProvers.TOP_CASE_TAC >> gvs [] >> BasicProvers.TOP_CASE_TAC >> gvs [] >> rw [] >> gvs []
QED

Theorem discC4_whnfAppI_iota:
  !mode env eager lv depth v args i.
  i < LENGTH args /\ (!ty b. v <> CL_Expr_lam ty b) /\
  CL_Cached_iotaTarget env (CL_Expr_getAppFn (CL_Expr_app v (EL i args))) =
    SOME (LENGTH (CL_Expr_getAppArgs (CL_Expr_app v (EL i args)))) ==>
  ?c us cv mI rP isK rules.
    CL_Expr_getAppFn (CL_Expr_app v (EL i args)) = CL_Expr_const c us /\
    CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
    LENGTH us = LENGTH cv.levelParams /\
    LENGTH (CL_Expr_getAppArgs (CL_Expr_app v (EL i args))) = mI + 1 /\
    CL_Cached_whnfAppI mode (CL_mkFEnv env) eager lv depth v args i =
    CL_StateT_bind
      (CL_Cached_iotaRecI mode (CL_mkFEnv env) eager lv depth c us cv mI rP isK rules
         (CL_Expr_getAppArgs (CL_Expr_app v (EL i args))))
      (\r. case r of
             NONE => CL_Cached_whnfAppI mode (CL_mkFEnv env) eager lv depth
                       (CL_Expr_app v (EL i args)) args (i + 1)
           | SOME e'' => CL_StateT_pure (CL_WhnfStep_cont
                           (CL_Expr_mkAppN e'' (DROP (i + 1) args))))
Proof
  rpt strip_tac >>
  qspecl_then [`mode`,`env`,`eager`,`lv`,`depth`,`v`,`args`,`i`] mp_tac discC4_whnfAppI_nonlam >>
  simp [] >> disch_then kall_tac >>
  Cases_on `CL_Expr_getAppFn (CL_Expr_app v (EL i args))` >> gvs [CL_Cached_iotaTarget_def] >>
  gvs [AllCaseEqs()] >> simp [CL_Cached_mkAppRange_eq, TAKE_LENGTH_ID]
QED

Theorem discC4_whnfAppW_nonlam:
  !mode r env depth v a rest. (!ty b. v <> CL_Expr_lam ty b) ==>
  CL_whnfAppW_FueledM mode r env depth v (a::rest) =
  CL_FueledM_bind (CL_iotaRec_FueledM mode r env depth (CL_Expr_app v a))
    (\r1. case r1 of
            NONE => CL_whnfAppW_FueledM mode r env depth (CL_Expr_app v a) rest
          | SOME e'' => CL_FueledM_pure (CL_WhnfStep_cont (CL_Expr_mkAppN e'' rest)))
Proof
  rpt strip_tac >> Cases_on `v` >> gvs [CL_whnfAppW_FueledM_def]
QED


Theorem discC4_iota_absent:
  (!c us cv mi rp isk rules. CL_Expr_getAppFn e = CL_Expr_const c us /\
    CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mi rp isk rules) ==>
    ~(LENGTH (CL_Expr_getAppArgs e) = mi + 1 /\ LENGTH us = LENGTH cv.levelParams)) ==>
  CL_Cached_Runs (CL_iotaRec_FueledM mode r env d e) NONE
Proof
  strip_tac >> simp [Once CL_iotaRec_FueledM_def] >>
  Cases_on `CL_Expr_getAppFn e` >> simp [CL_Cached_Runs_pure] >>
  rename1 `CL_Expr_getAppFn e = CL_Expr_const cn us` >> Cases_on `CL_Env_findQ env cn` >> simp [CL_Cached_Runs_pure] >>
  rename1 `CL_Env_findQ env cn = SOME ci` >> Cases_on `ci` >> simp [CL_Cached_Runs_pure] >>
  rename1 `CL_Env_findQ env cn = SOME (CL_ConstantInfo_recInfo cv mi rp isk rules)` >>
  `~(LENGTH (CL_Expr_getAppArgs e) = mi + 1 /\ LENGTH us = LENGTH cv.levelParams)`
    by (first_x_assum irule >> simp []) >>
  `~(LENGTH (CL_Expr_getAppArgs e) = mi + 1 /\ LENGTH us = LENGTH cv.levelParams /\
      IS_SOME (CL_Expr_peelPis (mi + 1) cv.type))` by metis_tac [] >>
  simp [CL_Cached_Runs_pure]
QED

Theorem discC4_app_bind:
  !r v a rest w.
  (!ty body. v <> CL_Expr_lam ty body) /\
  CL_Cached_Runs (CL_iotaRec_FueledM mode (CL_fueledFns mode eager env) env d (CL_Expr_app v a)) r /\
  (case r of NONE => CL_Cached_Runs (CL_whnfAppW_FueledM mode (CL_fueledFns mode eager env) env d (CL_Expr_app v a) rest) w
   | SOME e => w = CL_WhnfStep_cont (CL_Expr_mkAppN e rest)) ==>
  CL_Cached_Runs (CL_whnfAppW_FueledM mode (CL_fueledFns mode eager env) env d v (a::rest)) w
Proof
  rpt strip_tac >> simp [discC4_whnfAppW_nonlam] >>
  irule discC4_runs_bind_left >> simp [discC4_iotaRec_ok] >> qexists_tac `r` >>
  Cases_on `r` >> gvs [CL_Cached_Runs_pure, CL_FueledM_ok_pure, discC4_whnfAppW_ok]
QED

Theorem discC4_app_run:
  CL_Cached_SSimC CL_CheckMode_verified eager env f ==>
  CL_EnvWF env ==>
  !n args i v s0 w s1.
  LENGTH args - i = n ==>
  CL_Cached_CSOK CL_CheckMode_verified eager env s0 ==>
  CL_Expr_WScoped d v ==> CL_Cached_AllWS d args ==>
  CL_Cached_whnfAppI CL_CheckMode_verified (CL_mkFEnv env) eager f d v args i s0 = CL_Except_ok (w,s1) ==>
  CL_Cached_CSOK CL_CheckMode_verified eager env s1 /\
  CL_Cached_Runs (CL_whnfAppW_FueledM CL_CheckMode_verified
     (CL_fueledFns CL_CheckMode_verified eager env) env d v (DROP i args)) w /\
  CL_Cached_StepWS d w
Proof
  rpt disch_tac >> Induct >> rpt gen_tac >> rpt disch_tac
  >- (`~(i < LENGTH args)` by decide_tac >>
      qpat_x_assum `CL_Cached_whnfAppI _ _ _ _ _ _ _ _ _ = _` mp_tac >>
      simp [Once CL_Cached_whnfAppI_def, CL_StateT_pure_apply] >> strip_tac >>
      gvs [DROP_LENGTH_TOO_LONG, CL_whnfAppW_FueledM_def, CL_Cached_Runs_pure, CL_Cached_StepWS_def]) >>
  `i < LENGTH args /\ LENGTH args - (i+1) = n` by decide_tac >>
  `DROP i args = EL i args :: DROP (i + 1) args` by simp [CL_Cached_toList_drop_of_lt] >>
  `CL_Expr_WScoped d (EL i args)` by metis_tac [CL_Cached_AllWS_getElem] >>
  Cases_on `?ty body. v = CL_Expr_lam ty body`
  >- (gvs [] >>
      qspecl_then [`LENGTH args - (i+1)`,`args`,`i`,`i+1`,`body`,`s0`] mp_tac
        (Q.INST [`mode` |-> `CL_CheckMode_verified`, `lv` |-> `f`] discC4_betaPeelC_spec) >>
      `TAKE (i+1-i) (DROP i args) = [EL i args]` by simp [] >>
      simp [CL_Triple_CheckCM_run] >>
      impl_tac >- (qspecl_then [`d`,`ty`,`body`,`EL i args`,`[]`] mp_tac CL_Cached_wscoped_peel >> simp [CL_Expr_instantiateList_nil]) >>
      qpat_x_assum `CL_Cached_whnfAppI _ _ _ _ _ _ _ _ _ = _` mp_tac >>
      simp [Once CL_Cached_whnfAppI_def, CL_StateT_bind_pure, CL_whnfAppW_FueledM_def]) >>
  fs [] >>
  qabbrev_tac `e = CL_Expr_app v (EL i args)` >>
  `CL_Expr_WScoped d e` by simp [Abbr `e`, CL_Cached_wscoped_app_eq] >>
  `!r. CL_Cached_Runs (CL_iotaRec_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env) env d e) r /\
       (case r of NONE => CL_Cached_Runs (CL_whnfAppW_FueledM CL_CheckMode_verified
          (CL_fueledFns CL_CheckMode_verified eager env) env d e (DROP (i+1) args)) w
        | SOME m => w = CL_WhnfStep_cont (CL_Expr_mkAppN m (DROP (i+1) args))) ==>
       CL_Cached_Runs (CL_whnfAppW_FueledM CL_CheckMode_verified
         (CL_fueledFns CL_CheckMode_verified eager env) env d v (EL i args :: DROP (i+1) args)) w`
     by (simp [Abbr `e`] >> metis_tac [discC4_app_bind]) >>
  Cases_on `CL_Cached_iotaTarget env (CL_Expr_getAppFn e) = SOME (LENGTH (CL_Expr_getAppArgs e))`
  >- (gs [Abbr `e`] >>
      qspecl_then [`CL_CheckMode_verified`,`env`,`eager`,`f`,`d`,`v`,`args`,`i`] mp_tac discC4_whnfAppI_iota >>
      simp [] >> strip_tac >>
      qpat_x_assum `CL_Cached_whnfAppI _ _ _ _ _ _ _ _ _ = CL_Except_ok _` mp_tac >>
      simp [Once CL_StateT_bind_ok] >> strip_tac >>
      drule_then (drule_then (qspecl_then [`d`,`c`,`us`,`cv`,`mI`,`rP`,`isK`,`rules`,
              `CL_Expr_getAppArgs (CL_Expr_app v (EL i args))`,`s0`] mp_tac)) CL_Cached_iotaRecC_spec >>
      simp [CL_Triple_CheckCM_run, CL_Cached_allWS_getAppArgs] >>
      strip_tac >>
      `CL_Expr_mkAppN (CL_Expr_const c us) (TAKE (mI+1) (CL_Expr_getAppArgs (CL_Expr_app v (EL i args)))) = CL_Expr_app v (EL i args)`
         by (qpat_x_assum `LENGTH (CL_Expr_getAppArgs _) = _` (fn th => REWRITE_TAC [GSYM th]) >>
             simp [TAKE_LENGTH_ID] >> metis_tac [CL_Expr_mkAppN_getApp]) >>
      gs [] >> rename1 `CL_Cached_OptWS d r` >> Cases_on `r` >>
      gs [CL_StateT_pure_apply, CL_Cached_OptWS_def, CL_Cached_StepWS_def]
      >- (first_x_assum (qspecl_then [`args`,`i+1`,`CL_Expr_app v (EL i args)`,`s1'`,`w`,`s1`] mp_tac) >>
          simp [] >> strip_tac >> simp [] >>
          qpat_x_assum `!r. CL_Cached_Runs _ r /\ _ ==> _` (qspec_then `NONE` mp_tac) >> simp [])
      >- (gvs [CL_Cached_StepWS_def] >> rename1 `CL_Cached_Runs (CL_iotaRec_FueledM _ _ _ _ _) (SOME m)` >>
          conj_tac
          >- (qpat_x_assum `!r. CL_Cached_Runs _ r /\ _ ==> _` (qspec_then `SOME m` mp_tac) >> simp []) >>
          simp [CL_Cached_wscoped_mkAppN, CL_Cached_AllWS_drop])) >>
  `!cn us cv mi rp isk rules. CL_Expr_getAppFn e = CL_Expr_const cn us /\
    CL_Env_findQ env cn = SOME (CL_ConstantInfo_recInfo cv mi rp isk rules) ==>
    ~(LENGTH (CL_Expr_getAppArgs e) = mi + 1 /\ LENGTH us = LENGTH cv.levelParams)`
      by (rpt strip_tac >> fs [CL_Cached_iotaTarget_def]) >>
  `CL_Cached_Runs (CL_iotaRec_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env) env d e) NONE`
      by (irule discC4_iota_absent >> rpt strip_tac >> metis_tac []) >>
  `CL_Cached_whnfAppI CL_CheckMode_verified (CL_mkFEnv env) eager f d v args i =
   CL_Cached_whnfAppI CL_CheckMode_verified (CL_mkFEnv env) eager f d e args (i+1)`
      by (qspecl_then [`CL_CheckMode_verified`,`env`,`eager`,`f`,`d`,`v`,`args`,`i`] mp_tac discC4_whnfAppI_noiota >> simp [Abbr `e`]) >>
  first_x_assum (qspecl_then [`args`,`i+1`,`e`,`s0`,`w`,`s1`] mp_tac) >> gs [] >> strip_tac >> simp [] >>
  qpat_x_assum `!r. CL_Cached_Runs _ r /\ _ ==> _` (qspec_then `NONE` mp_tac) >> simp []
QED

Theorem discC4_proj_ok:
  CL_FueledM_ok (CL_reduceProjCore_FueledM mode (CL_fueledFns mode eager env) env d sn ip i)
Proof
  simp [CL_FueledM_ok_def, CL_reduceProjCore_atF] >> metis_tac [CL_reduceProjCore_mono]
QED

Theorem discC4_if_StBind:
  (if c then CL_StateT_bind m k else CL_StateT_bind n k) = CL_StateT_bind (if c then m else n) k
Proof
  Cases_on `c` >> simp []
QED

Theorem discC4_if_FBind:
  (if c then CL_FueledM_bind m k else CL_FueledM_bind n k) = CL_FueledM_bind (if c then m else n) k
Proof
  Cases_on `c` >> simp []
QED

Theorem discC4_if_apply:
  (if c then m else n) s = if c then m s else n s
Proof
  Cases_on `c` >> simp []
QED

Theorem discC4_norm_run:
  CL_Cached_SSimC CL_CheckMode_verified eager env f ==>
  CL_Cached_CSOK CL_CheckMode_verified eager env s0 ==> CL_Expr_WScoped d i ==>
  (if c then CL_Cached_whnfCoreI CL_CheckMode_verified (CL_mkFEnv env) eager f T d i s0
   else CL_Cached_whnfI CL_CheckMode_verified (CL_mkFEnv env) eager f d i s0) = CL_Except_ok (v,s1) ==>
  CL_Cached_CSOK CL_CheckMode_verified eager env s1 /\ CL_Expr_WScoped d v /\
  CL_Cached_Runs (if c then (CL_fueledFns CL_CheckMode_verified eager env).whnfCore T d i
                  else (CL_fueledFns CL_CheckMode_verified eager env).whnf d i) v
Proof
  Cases_on `c` >> simp [] >> rpt disch_tac
  >- (drule_then (qspecl_then [`T`,`s0`,`d`,`i`] mp_tac) CL_Cached_SSimC_whnfCore_spec >>
      simp [CL_Triple_CheckCM_run] >> disch_then drule >> simp [])
  >- (drule_then (qspecl_then [`s0`,`d`,`i`] mp_tac) CL_Cached_SSimC_whnf_spec >>
      simp [CL_Triple_CheckCM_run] >> disch_then drule >> simp [])
QED

Theorem discC4_proj_run:
  CL_Cached_SSimC CL_CheckMode_verified eager env f ==>
  CL_Cached_CSOK CL_CheckMode_verified eager env s0 ==> CL_Expr_WScoped d i ==>
  CL_StateT_bind (CL_Cached_reduceProjCoreI CL_CheckMode_verified (CL_mkFEnv env) eager f d sn ip v)
    (\r. case r of SOME m => CL_StateT_pure (CL_WhnfStep_cont m)
     | NONE => CL_StateT_pure (CL_WhnfStep_done (CL_Expr_proj sn ip i))) s0 = CL_Except_ok (w,s1) ==>
  CL_Expr_WScoped d v ==>
  CL_Cached_CSOK CL_CheckMode_verified eager env s1 /\
  CL_Cached_Runs (CL_FueledM_bind (CL_reduceProjCore_FueledM CL_CheckMode_verified
      (CL_fueledFns CL_CheckMode_verified eager env) env d sn ip v)
    (\r. case r of SOME m => CL_FueledM_pure (CL_WhnfStep_cont m)
     | NONE => CL_FueledM_pure (CL_WhnfStep_done (CL_Expr_proj sn ip i)))) w /\ CL_Cached_StepWS d w
Proof
  simp [Once CL_StateT_bind_ok] >> rpt (DISCH_TAC ORELSE GEN_TAC) >>
  qpat_x_assum `?a ss. _` strip_assume_tac >>
  drule_then (qspecl_then [`d`,`sn`,`ip`,`v`,`s0`] mp_tac) CL_Cached_reduceProjCoreC_spec >>
  simp [CL_Triple_CheckCM_run] >> strip_tac >>
  rename1 `CL_Cached_OptWS d r` >> Cases_on `r` >> gvs [CL_StateT_pure_apply, CL_Cached_OptWS_def, CL_Cached_StepWS_def,
     CL_Cached_wscoped_proj_eq] >>
  irule discC4_runs_bind_left >> simp [discC4_proj_ok] >>
  FIRST [qexists_tac `NONE` >> simp [CL_FueledM_ok_pure, CL_Cached_Runs_pure] >> NO_TAC,
         qexists_tac `SOME x` >> simp [CL_FueledM_ok_pure, CL_Cached_Runs_pure]]
QED

(* Lean: ConLeche.Cached.whnfCoreStepC_spec  Verify_Cached_DiscC4.lean:414 *)
Theorem CL_Cached_whnfCoreStepC_spec:
  !(eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC CL_CheckMode_verified eager env f ==>
    CL_EnvWF env ==>
    (!(c:bool) (d:num) (i:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM
         (CL_Cached_whnfCoreStepI CL_CheckMode_verified (CL_mkFEnv env) eager f c d (CL_Expr_getAppFn i) i)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_WhnfStep) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified eager env s' /\
            CL_Cached_Runs
              (CL_whnfCoreStepW_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env)
                 env
                 c
                 d
                 i)
              v /\
            CL_Cached_StepWS d v))
Proof
  simp [CL_Triple_CheckCM_run] >> rpt (GEN_TAC ORELSE DISCH_TAC) >>
  qpat_x_assum `CL_Cached_whnfCoreStepI _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  Cases_on `i` >> simp [Once CL_Cached_whnfCoreStepI_def, CL_whnfCoreStepW_FueledM_def,
     CL_StateT_pure_apply, CL_StateT_throw_apply, CL_Cached_Runs_pure, CL_Cached_StepWS_def] >>
  TRY (strip_tac >> gvs [CL_Cached_StepWS_def] >> NO_TAC)
  >~ [`CL_Cached_inst1M b a 0`] >-
    (rename1 `CL_Cached_inst1M b a 0` >> simp [Once CL_StateT_bind_ok] >> strip_tac >>
     drule_then (qspecl_then [`b`,`a`,`0`] mp_tac) CL_Cached_inst1M_spec >>
     simp [CL_Triple_CheckCM_run] >> strip_tac >>
     gs [CL_StateT_pure_apply, CL_Cached_wscoped_letE_eq] >>
     rw [] >> simp [CL_Cached_wscoped_instantiate1_gen, CL_Cached_StepWS_def, CL_Cached_Runs_pure])
  >~ [`CL_Expr_proj sn ip pe`] >-
    (rename1 `CL_Expr_proj sn ip pe` >> gs [CL_Cached_wscoped_proj_eq] >>
     simp [discC4_if_StBind, discC4_if_FBind] >> simp [Once CL_StateT_bind_ok, discC4_if_apply] >> strip_tac >>
     rename1 `CL_StateT_bind (CL_Cached_reduceProjCoreI _ _ _ _ _ _ _ a) _ sa = _` >>
     `CL_Cached_CSOK CL_CheckMode_verified eager env sa /\ CL_Expr_WScoped d a /\
      CL_Cached_Runs (if c then (CL_fueledFns CL_CheckMode_verified eager env).whnfCore T d pe
                      else (CL_fueledFns CL_CheckMode_verified eager env).whnf d pe) a`
        by (irule discC4_norm_run >> metis_tac []) >>
     drule_all discC4_proj_run >> strip_tac >>
     simp [] >> irule discC4_runs_bind_left >> conj_tac
     >- (Cases_on `c` >> simp [discC4_fueled_ok6]) >>
     qexists_tac `a` >> simp [] >>
     irule CL_FueledM_ok_bind >> simp [discC4_proj_ok] >> Cases >> simp [CL_FueledM_ok_pure]) >>
  rename1 `CL_Expr_app fnc arg` >>
  Cases_on `CL_Cached_isStuckHeadC (CL_Expr_getAppFn (CL_Expr_app fnc arg))` >> simp []
  >- (drule_then (drule_then (qspecl_then [`c`,`d`,`CL_Expr_app fnc arg`,`s0`] mp_tac)) CL_Cached_whnfStuckC_spec >>
      simp [CL_Triple_CheckCM_run]) >>
  simp [CL_StateT_bind_pure, CL_Cached_getAppArgsArr_toList] >>
  simp [Once CL_StateT_bind_ok] >> strip_tac >>
  rename1 `CL_Cached_whnfAppI _ _ _ _ _ a _ 0 sa = _` >>
  `CL_Expr_WScoped d (CL_Expr_getAppFn (CL_Expr_app fnc arg))`
    by (irule CL_Cached_wscoped_getAppFn >> simp []) >>
  drule_then (qspecl_then [`c`,`s0`,`d`,`CL_Expr_getAppFn (CL_Expr_app fnc arg)`] mp_tac) CL_Cached_SSimC_whnfCore_spec >>
  simp [CL_Triple_CheckCM_run] >> strip_tac >>
  `CL_Cached_AllWS d (CL_Expr_getAppArgs (CL_Expr_app fnc arg))` by simp [CL_Cached_allWS_getAppArgs] >>
  qspecl_then [`LENGTH (CL_Expr_getAppArgs (CL_Expr_app fnc arg))`,
    `CL_Expr_getAppArgs (CL_Expr_app fnc arg)`,`0`,`a`,`sa`,`v`,`s'`] mp_tac
      (UNDISCH_ALL discC4_app_run) >>
  simp [] >> strip_tac >>
  simp [] >> irule discC4_runs_bind_left >> simp [discC4_fueled_whnfCore_ok] >>
  qexists_tac `a` >> simp [discC4_whnfAppW_ok]
QED
