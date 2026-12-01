Theory CL3_Verify_Cached_DiscC4_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CoreC CLT3_Cached_ExprOpsC CLT3_Cached_StateC
  CLT3_Kernel_Core CLT3_Kernel_Env CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CL_Kernel_ExprOps_1 CLT_Kernel_Name CLT_Verify_EnvWF CLT_Verify_Shift CL_Kernel_CoreDefs_1 CLT3_Kernel_Error CLT3_Kernel_FEnv
  CL_T3PairM CL_T3Triple CL_T3FEnvOk CL_T3InstancesPairM CL_T3TeleS CL_Verify_InferLemmas_1 CLT_Kernel_PropRead
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2
  CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6
  CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10
  CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14
  CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16 CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18
  CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20 CL3_Verify_BetaSpine_21 CL3_Verify_BetaSpine_22
  CL3_Verify_BetaSpine_23 CL3_Verify_BetaSpine_24 CL3_Verify_BetaSpine_25 CL3_Verify_BetaSpine_26
  CL3_Verify_BetaSpine_27 CL3_Verify_BetaSpine_28 CL3_Verify_BetaSpine_29 CL3_Verify_BetaSpine_30
  CL3_Verify_BetaSpine_31 CL3_Verify_BetaSpine_32 CL3_Verify_BetaSpine_33 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4
  CL3_Verify_Fueled_5 CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3
  CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5 CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7
  CL3_Verify_Cached_DiscC1_8 CL3_Verify_ProjGuard_1 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2
  CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6
  CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10
  CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14
  CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18
  CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20 CL3_Verify_Cached_DiscC3_1 CL3_Verify_Cached_DiscC3_2
  CL3_Verify_Cached_DiscC3_3 CL3_Verify_Cached_DiscC3_4 CL3_Verify_Cached_DiscC3_5 CL3_Verify_Cached_DiscC3_6
  CL3_Verify_Cached_DiscC3_7 CL3_Verify_Cached_DiscC3_8 CL3_Verify_Cached_DiscC3_9 CL3_Verify_EnvBound_1
  CL3_Verify_Cached_DiscC4_1 CL3_Verify_Cached_DiscC4_2 CL3_Verify_Cached_DiscC4_3 CL3_Verify_Cached_DiscC4_4
  CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6 CL3_Verify_Cached_DiscC4_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.betaPeelC_spec  Verify_Cached_DiscC4.lean:334 *)
(* Array.extract s n = TAKE (n - s) (DROP s args) (Array = list) *)
Theorem CL_Cached_betaPeelC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (lv:num) (d:num) (n:num) (args:CL_Expr list) (j:num) (i:num)
   (t:CL_Expr) (s0:CL_Cached_CState).
    LENGTH args - i = n ==>
    j <= i ==>
    CL_Cached_CSOK mode eager env s0 ==>
    CL_Expr_WScoped d (CL_Expr_instantiateList t (REVERSE (TAKE (i - j) (DROP j args))) 0) ==>
    CL_Cached_AllWS d args ==>
    CL_Triple_CheckCM (CL_Cached_betaPeelI mode (CL_mkFEnv env) eager lv d t j args i)
      (\(s:CL_Cached_CState). s = s0)
      (\(v:CL_WhnfStep) (s':CL_Cached_CState).
         CL_Cached_CSOK mode eager env s' /\
         CL_Cached_Runs
           (CL_betaPeelW_FueledM mode (CL_fueledFns mode eager env) env d t
              (REVERSE (TAKE (i - j) (DROP j args))) (DROP i args))
           v /\
         CL_Cached_StepWS d v)
Proof
  rpt gen_tac >> qid_spec_tac ‘s0’ >> qid_spec_tac ‘t’ >>
  qid_spec_tac ‘i’ >> qid_spec_tac ‘j’ >> qid_spec_tac ‘args’ >>
  Induct_on ‘n’ >> rpt strip_tac
  >- (‘~(i < LENGTH args)’ by decide_tac >>
      simp [CL_Cached_toList_drop_of_ge, Once CL_Cached_betaPeelI_def,
            CL_betaPeelW_FueledM_def, CL_Triple_CheckCM_def,
            Once CL_StateT_bind_ok, CL_StateT_pure_apply,
            CL_Expr_instantiateRevRange_spec, CL_Cached_Runs_pure_eq,
            CL_Cached_StepWS_cont_eq] >> metis_tac [])
  >> ‘i < LENGTH args’ by decide_tac
  >> ‘LENGTH args - (i + 1) = n’ by decide_tac
  >> ‘CL_Expr_WScoped d (EL i args)’ by metis_tac [CL_Cached_AllWS_getElem]
  >> ‘DROP i args = EL i args :: DROP (i + 1) args’ by
       metis_tac [CL_Cached_toList_drop_of_lt]
  >> ‘CL_Cached_AllWS d (DROP i args)’ by metis_tac [CL_Cached_AllWS_drop]
  >> namedCases_on ‘t’ ["bi", "fi ft", "sl", "c us", "g a", "ty body", "dom cod", "ty' v' b'", "l", "sn idx e"]
  >> simp [Once CL_Cached_betaPeelI_def, Once CL_betaPeelW_FueledM_def,
           CL_Triple_CheckCM_def, Once CL_StateT_bind_ok, CL_StateT_pure_apply,
           CL_Cached_mkAppRange_rest, CL_Expr_instantiateRevRange_spec,
           CL_Cached_Runs_pure_eq, CL_Cached_StepWS_cont_eq,
           CL_Cached_wscoped_mkAppN]
  >> TRY (rpt strip_tac >> gvs [CL_Cached_wscoped_mkAppN] >> NO_TAC)
  >> ‘CL_Expr_WScoped d
        (CL_Expr_instantiateList body (EL i args :: REVERSE (TAKE (i - j) (DROP j args))) 0)’ by
       (qspecl_then [‘d’,‘ty’,‘body’,‘EL i args’,‘REVERSE (TAKE (i - j) (DROP j args))’]
          mp_tac CL_Cached_wscoped_peel >> simp [])
  >> qpat_x_assum ‘!args j i t s0. _’
       (qspecl_then [‘args’,‘j’,‘i + 1’,‘body’,‘s0’] mp_tac)
  >> simp [CL_Cached_extract_rev_succ, CL_Triple_CheckCM_def,
           DECIDE “j <= i ==> j <= i + 1”]
QED

Theorem discC4_iota_ok:
  CL_FueledM_ok (CL_iotaRec_FueledM mode (CL_fueledFns mode eager env) env d x)
Proof
  rw [CL_FueledM_ok_def, CL_iotaRec_atF] >>
  qspecl_then [‘mode’,‘eager’,‘env’,‘d’,‘x’,‘f’,‘f'’] mp_tac CL_iotaRec_mono >>
  simp []
QED

Theorem discC4_iota_runs_bind:
  CL_Cached_Runs
    (CL_iotaRec_FueledM mode (CL_fueledFns mode eager env) env d x) a /\
  CL_Cached_Runs (k a) w /\ CL_FueledM_ok (k a) ==>
  CL_Cached_Runs
    (CL_FueledM_bind (CL_iotaRec_FueledM mode (CL_fueledFns mode eager env) env d x) k) w
Proof
  rw [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_Except_bind_ok,
      CL_FueledM_ok_def, CL_iotaRec_atF] >>
  rename1 ‘CL_iotaRec_CheckM mode (CL_pureFns mode eager env ff) env d x = CL_Except_ok a’ >>
  rename1 ‘k a gg = CL_Except_ok w’ >>
  qexistsl_tac [‘MAX ff gg’, ‘a’] >>
  conj_tac
  >- (qspecl_then [‘mode’,‘eager’,‘env’,‘d’,‘x’,‘ff’,‘MAX ff gg’] mp_tac CL_iotaRec_mono >>
      simp [MAX_LE])
  >> qpat_x_assum ‘!f f' v. f <= f' /\ k a f = _ ==> _’
       (qspecl_then [‘gg’,‘MAX ff gg’,‘w’] mp_tac) >> simp [MAX_LE]
QED

Theorem discC4_beta_ok:
  !xs t acc. CL_FueledM_ok (CL_betaPeelW_FueledM mode r env d t acc xs)
Proof
  Induct >> simp [Once CL_betaPeelW_FueledM_def, CL_FueledM_ok_pure] >>
  rpt gen_tac >> Cases_on ‘t’ >> simp [CL_FueledM_ok_pure]
QED

Theorem discC4_whnf_ok:
  !xs v. CL_FueledM_ok (CL_whnfAppW_FueledM mode (CL_fueledFns mode eager env) env d v xs)
Proof
  Induct >> simp [Once CL_whnfAppW_FueledM_def, CL_FueledM_ok_pure] >>
  rpt gen_tac >> Cases_on ‘v’ >> simp [discC4_beta_ok] >>
  irule CL_FueledM_ok_bind >> simp [discC4_iota_ok] >>
  Cases >> simp [CL_FueledM_ok_pure]
QED

Theorem discC4_iota_dispatch:
  CL_Cached_SSimC CL_CheckMode_verified eager env f /\ CL_EnvWF env /\
  CL_Cached_CSOK CL_CheckMode_verified eager env s /\ CL_Expr_WScoped d x /\
  (!a s1. CL_Cached_CSOK CL_CheckMode_verified eager env s1 /\
          CL_Cached_OptWS d a /\
          CL_Cached_Runs
            (CL_iotaRec_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env) env d x) a ==>
          k a s1 = CL_Except_ok ((w:CL_WhnfStep),(s':CL_Cached_CState)) ==> P) ==>
  (case CL_Expr_getAppFn x of
     CL_Expr_const c us =>
       (case CL_FEnv_findQ (CL_mkFEnv env) c of
          SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) =>
            (if CL_Cached_iotaNumArgs x 0 = mI + 1 /\ LENGTH us = LENGTH cv.levelParams then
              CL_StateT_bind
                (CL_Cached_iotaRecI CL_CheckMode_verified (CL_mkFEnv env) eager f d c us cv mI rP isK rules
                  (CL_Cached_getAppArgsArr x)) k
             else k NONE)
        | _ => k NONE)
   | _ => k NONE) s = CL_Except_ok (w,s') ==> P
Proof
  strip_tac >>
  ‘CL_Cached_iotaTarget env (CL_Expr_getAppFn x) <>
     SOME (LENGTH (CL_Expr_getAppArgs x)) ==> k NONE s = CL_Except_ok (w,s') ==> P’ by
    (rpt strip_tac >>
     qpat_x_assum ‘!a s1. _’ (qspecl_then [‘NONE’,‘s’] mp_tac) >>
     simp [CL_Cached_OptWS_none_eq] >>
     metis_tac [CL_Cached_Runs_pure, CL_Cached_iotaRec_none_of_target]) >>
  namedCases_on ‘CL_Expr_getAppFn x’ ["bi", "fi ft", "sl", "c us", "g a", "ty body", "dom cod", "ty' v' b'", "l", "sn idx e"] >>
  fs [CL_Cached_iotaTarget_def, CL_Cached_mkFEnv_find_fun] >>
  namedCases_on ‘CL_Env_findQ env c’ ["", "ci"] >> gs [] >>
  namedCases_on ‘ci’ ["cv", "cv val0 hint", "cv", "cv caps", "cv np nf ind", "cv mi rp ik rules"] >> gs [] >>
  Cases_on ‘LENGTH us = LENGTH cv.levelParams’ >> gs [CL_Cached_iotaNumArgs_eq_length] >>
  Cases_on ‘LENGTH (CL_Expr_getAppArgs x) = mi + 1’ >> gs [CL_Cached_getAppArgsArr_toList] >>
  simp [Once CL_StateT_bind_ok] >> rpt strip_tac >>
  ‘CL_Cached_AllWS d (CL_Expr_getAppArgs x)’ by metis_tac [CL_Cached_allWS_getAppArgs] >>
  ‘CL_Expr_mkAppN (CL_Expr_const c us) (CL_Expr_getAppArgs x) = x’ by
    metis_tac [CL_Expr_mkAppN_getApp] >>
  mp_tac (Q.SPECL [‘eager’,‘env’,‘f’] CL_Cached_iotaRecC_spec) >>
  asm_rewrite_tac [] >>
  disch_then (qspecl_then [‘d’,‘c’,‘us’,‘cv’,‘mi’,‘rp’,‘ik’,‘rules’,
    ‘CL_Expr_getAppArgs x’,‘s’] mp_tac) >>
  simp [CL_Triple_CheckCM_def, TAKE_LENGTH_ID_rwt] >>
  strip_tac >>
  qpat_x_assum ‘!a s1. _’ (qspecl_then [‘a’,‘s1’] mp_tac) >> simp []
QED

Theorem discC4_whnfAppI_nonlam:
  i < LENGTH args /\ (!ty body. v <> CL_Expr_lam ty body) ==>
  CL_Cached_whnfAppI mode fe eager f d v args i =
    let x = CL_Expr_app v (EL i args) in
    let k = (\r. case r of
         SOME e => CL_StateT_pure (CL_WhnfStep_cont (CL_Cached_mkAppRange e args (i + 1) (LENGTH args)))
       | NONE => CL_Cached_whnfAppI mode fe eager f d x args (i + 1)) in
    case CL_Expr_getAppFn x of
      CL_Expr_const c us =>
        (case CL_FEnv_findQ fe c of
           SOME (CL_ConstantInfo_recInfo cv mi rp ik rules) =>
             (if CL_Cached_iotaNumArgs x 0 = mi + 1 /\ LENGTH us = LENGTH cv.levelParams then
                CL_StateT_bind
                  (CL_Cached_iotaRecI mode fe eager f d c us cv mi rp ik rules (CL_Cached_getAppArgsArr x)) k
              else k NONE)
         | _ => k NONE)
    | _ => k NONE
Proof
  strip_tac >> Cases_on ‘v’ >> gvs [Once CL_Cached_whnfAppI_def, CL_StateT_bind_pure]
QED

Theorem discC4_whnfAppW_nonlam:
  (!ty body. v <> CL_Expr_lam ty body) ==>
  CL_whnfAppW_FueledM mode r env d v (a :: rest) =
    CL_FueledM_bind (CL_iotaRec_FueledM mode r env d (CL_Expr_app v a))
      (\z. case z of
         SOME e => CL_FueledM_pure (CL_WhnfStep_cont (CL_Expr_mkAppN e rest))
       | NONE => CL_whnfAppW_FueledM mode r env d (CL_Expr_app v a) rest)
Proof
  strip_tac >> Cases_on ‘v’ >> gvs [Once CL_whnfAppW_FueledM_def]
QED

(* Lean: ConLeche.Cached.whnfAppC_spec  Verify_Cached_DiscC4.lean:361 *)
Theorem CL_Cached_whnfAppC_spec:
  !(eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC CL_CheckMode_verified eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (n:num) (args:CL_Expr list) (i:num) (v:CL_Expr) (s0:CL_Cached_CState).
       LENGTH args - i = n ==>
       CL_Cached_CSOK CL_CheckMode_verified eager env s0 ==>
       CL_Expr_WScoped d v ==>
       CL_Cached_AllWS d args ==>
       CL_Triple_CheckCM (CL_Cached_whnfAppI CL_CheckMode_verified (CL_mkFEnv env) eager f d v args i)
         (\(s:CL_Cached_CState). s = s0)
         (\(w:CL_WhnfStep) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified eager env s' /\
            CL_Cached_Runs
              (CL_whnfAppW_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env) env d
                 v
                 (DROP i args))
              w /\
            CL_Cached_StepWS d w))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >>
  Induct_on ‘n’ >> rpt strip_tac
  >- (‘~(i < LENGTH args)’ by decide_tac >>
      simp [CL_Cached_toList_drop_of_ge, Once CL_Cached_whnfAppI_def,
            CL_whnfAppW_FueledM_def, CL_Triple_CheckCM_def, CL_StateT_pure_apply,
            CL_Cached_Runs_pure_eq, CL_Cached_StepWS_done_eq] >> metis_tac [])
  >> ‘i < LENGTH args’ by decide_tac
  >> ‘LENGTH args - (i + 1) = n’ by decide_tac
  >> ‘CL_Expr_WScoped d (EL i args)’ by metis_tac [CL_Cached_AllWS_getElem]
  >> ‘DROP i args = EL i args :: DROP (i + 1) args’ by
       metis_tac [CL_Cached_toList_drop_of_lt]
  >> Cases_on ‘?ty body. v = CL_Expr_lam ty body’
  >- (qpat_x_assum ‘?ty body. v = CL_Expr_lam ty body’
        (qx_choose_then ‘ty’ (qx_choose_then ‘body’ SUBST_ALL_TAC)) >>
      ‘CL_Expr_WScoped d (CL_Expr_instantiateList body [EL i args] 0)’ by
        (qspecl_then [‘d’,‘ty’,‘body’,‘EL i args’,‘[]’] mp_tac CL_Cached_wscoped_peel >>
         simp [CL_Expr_instantiateList_nil]) >>
      simp [Once CL_Cached_whnfAppI_def, Once CL_whnfAppW_FueledM_def] >>
      qspecl_then [‘CL_CheckMode_verified’,‘eager’,‘env’,‘f’,‘d’,‘n’,‘args’,‘i’,‘i + 1’,
                   ‘body’,‘s0’] mp_tac CL_Cached_betaPeelC_spec >>
      simp [CL_Cached_extract_rev_single, DECIDE “(i:num) <= i + 1”])
  >> ‘!ty body. v <> CL_Expr_lam ty body’ by metis_tac []
  >> simp [discC4_whnfAppI_nonlam, discC4_whnfAppW_nonlam, CL_Triple_CheckCM_def]
  >> rpt gen_tac
  >> match_mp_tac (SIMP_RULE (srw_ss()) [] (Q.INST [‘k’ |-> ‘\r.
        case r of
          NONE => CL_Cached_whnfAppI CL_CheckMode_verified (CL_mkFEnv env) eager f d
                    (CL_Expr_app v (EL i args)) args (i + 1)
        | SOME e => CL_StateT_pure
            (CL_WhnfStep_cont (CL_Cached_mkAppRange e args (i + 1) (LENGTH args)))’]
        discC4_iota_dispatch))
  >> simp [CL_Cached_wscoped_app_eq]
  >> Cases
  >- (simp [] >> gen_tac >> strip_tac >> disch_tac >>
      qpat_x_assum ‘!args i v s0. _’
        (qspecl_then [‘args’,‘i + 1’,‘CL_Expr_app v (EL i args)’,‘s1’] mp_tac) >>
      simp [CL_Triple_CheckCM_def, CL_Cached_wscoped_app_eq] >>
      strip_tac >> simp [] >>
      irule discC4_iota_runs_bind >> qexists_tac ‘NONE’ >> simp [discC4_whnf_ok])
  >> simp [CL_StateT_pure_apply, CL_Cached_mkAppRange_rest,
           CL_Cached_OptWS_some_eq, CL_Cached_StepWS_cont_eq] >>
  rpt strip_tac >> gvs []
  >- (irule discC4_iota_runs_bind >> qexists_tac ‘SOME x’ >>
      simp [CL_Cached_Runs_pure, CL_FueledM_ok_pure])
  >> simp [CL_Cached_StepWS_cont_eq]
  >> metis_tac [CL_Cached_AllWS_drop, CL_Cached_wscoped_mkAppN]
QED
