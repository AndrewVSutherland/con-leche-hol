Theory CL3_Verify_Cached_DiscC4_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Cached_CoreC CLT_Kernel_ExprOps CLT_Kernel_Env CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4
  CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8
  CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12
  CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16
  CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18 CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20
  CL3_Verify_BetaSpine_21 CL3_Verify_BetaSpine_22 CL3_Verify_BetaSpine_23 CL3_Verify_BetaSpine_24
  CL3_Verify_BetaSpine_25 CL3_Verify_BetaSpine_26 CL3_Verify_BetaSpine_27 CL3_Verify_BetaSpine_28
  CL3_Verify_BetaSpine_29 CL3_Verify_BetaSpine_30 CL3_Verify_BetaSpine_31 CL3_Verify_BetaSpine_32
  CL3_Verify_BetaSpine_33 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3
  CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7
  CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_DiscC4_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem discC4_appW_cons:
  (!ty b. v <> CL_Expr_lam ty b) ==>
  CL_whnfAppW_FueledM mode r env d v (a::rest) =
    CL_FueledM_bind (CL_iotaRec_FueledM mode r env d (CL_Expr_app v a))
      (\o1. case o1 of
          NONE => CL_whnfAppW_FueledM mode r env d (CL_Expr_app v a) rest
        | SOME e => CL_FueledM_pure (CL_WhnfStep_cont (CL_Expr_mkAppN e rest)))
Proof
  Cases_on `v` >> simp [Once CL_whnfAppW_FueledM_def]
QED

Theorem discC4_pure_bind:
  CL_FueledM_bind (CL_FueledM_pure a) f = f a
Proof
  simp [FUN_EQ_THM, CL_FueledM_bind_def, CL_FueledM_pure_def, CL_Except_bind_simps]
QED

(* Lean: ConLeche.Cached.whnfAppW_noIota  Verify_Cached_DiscC4.lean:162 *)
Theorem CL_Cached_whnfAppW_noIota:
  !(eager:bool) (env:CL_Env) (d:num) (h:CL_Expr).
    CL_Cached_isStuckHeadC h ==>
    (!(args:CL_Expr list) (v:CL_Expr).
       CL_Expr_getAppFn v = h ==>
       (!(k:num).
          CL_Cached_iotaTarget env h = SOME k ==>
          k <= LENGTH (CL_Expr_getAppArgs v) \/ LENGTH (CL_Expr_getAppArgs v) + LENGTH args < k) ==>
       CL_whnfAppW_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env) env d v args =
         CL_FueledM_pure (CL_WhnfStep_done (CL_Expr_mkAppN v args)))
Proof
  rpt gen_tac >> disch_tac >> Induct_on `args`
  >- simp [Once CL_whnfAppW_FueledM_def, CL_Expr_mkAppN_def] >>
  rpt gen_tac >> disch_tac >> disch_tac >>
  ‘!ty b. v <> CL_Expr_lam ty b’ by metis_tac [CL_Cached_ne_lam_of_getAppFn] >>
  ‘CL_Expr_getAppFn (CL_Expr_app v h') = h’ by simp [CL_Expr_getAppFn_def] >>
  ‘CL_Cached_iotaTarget env h <> SOME (LENGTH (CL_Expr_getAppArgs (CL_Expr_app v h')))’ by
    (simp [CL_Expr_getAppArgs_def] >> strip_tac >>
     qpat_x_assum ‘!k:num. CL_Cached_iotaTarget env h = SOME k ==> _’
       (qspec_then ‘LENGTH (CL_Expr_getAppArgs v) + 1’ mp_tac) >>
     simp [ADD1] >> decide_tac) >>
  ‘CL_iotaRec_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env)
      env d (CL_Expr_app v h') = CL_FueledM_pure NONE’ by
    metis_tac [CL_Cached_iotaRec_none_of_target] >>
  simp [Once discC4_appW_cons, discC4_pure_bind, CL_Expr_mkAppN_def] >>
  first_x_assum irule >> simp [CL_Expr_getAppArgs_def] >>
  rpt strip_tac >>
  qpat_x_assum ‘!k:num. CL_Cached_iotaTarget env h = SOME k ==> _’
    (drule_then strip_assume_tac) >> fs [ADD1] >> decide_tac
QED

(* Lean: ConLeche.Cached.whnfAppW_iota  Verify_Cached_DiscC4.lean:186 *)
Theorem CL_Cached_whnfAppW_iota:
  !(eager:bool) (env:CL_Env) (d:num) (h:CL_Expr).
    CL_Cached_isStuckHeadC h ==>
    (!(k:num).
       CL_Cached_iotaTarget env h = SOME k ==>
       (!(args:CL_Expr list) (v:CL_Expr).
          CL_Expr_getAppFn v = h ==>
          LENGTH (CL_Expr_getAppArgs v) < k ==>
          k <= LENGTH (CL_Expr_getAppArgs v) + LENGTH args ==>
          CL_whnfAppW_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env) env d v
            args =
            CL_FueledM_bind
              (CL_iotaRec_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env) env d
                 (CL_Expr_mkAppN v (TAKE (k - LENGTH (CL_Expr_getAppArgs v)) args)))
              (\(oo:CL_Expr option).
                 case oo of
                   SOME (e'':CL_Expr) =>
                       CL_FueledM_pure
                         (CL_WhnfStep_cont
                            (CL_Expr_mkAppN e'' (DROP (k - LENGTH (CL_Expr_getAppArgs v)) args)))
                 | NONE => CL_FueledM_pure (CL_WhnfStep_done (CL_Expr_mkAppN v args)))))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >> Induct_on `args`
  >- (simp [] >> decide_tac) >>
  rpt gen_tac >> disch_tac >> disch_tac >> disch_tac >>
  ‘!ty b. v <> CL_Expr_lam ty b’ by metis_tac [CL_Cached_ne_lam_of_getAppFn] >>
  ‘CL_Expr_getAppFn (CL_Expr_app v h') = h’ by simp [CL_Expr_getAppFn_def] >>
  ‘LENGTH (CL_Expr_getAppArgs (CL_Expr_app v h')) = LENGTH (CL_Expr_getAppArgs v) + 1’ by
    simp [CL_Expr_getAppArgs_def] >>
  simp [Once discC4_appW_cons] >>
  Cases_on `k = LENGTH (CL_Expr_getAppArgs v) + 1`
  >- (
    ‘k - LENGTH (CL_Expr_getAppArgs v) = SUC 0’ by decide_tac >>
    ‘CL_whnfAppW_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env)
       env d (CL_Expr_app v h') args =
       CL_FueledM_pure (CL_WhnfStep_done (CL_Expr_mkAppN (CL_Expr_app v h') args))’ by
      (qspecl_then [‘eager’, ‘env’, ‘d’, ‘h’] mp_tac CL_Cached_whnfAppW_noIota >>
       simp [] >> disch_then (qspecl_then [‘args’, ‘CL_Expr_app v h'’] mp_tac) >> simp []) >>
    simp [CL_Expr_mkAppN_def]) >>
  ‘CL_Cached_iotaTarget env h <> SOME (LENGTH (CL_Expr_getAppArgs (CL_Expr_app v h')))’ by simp [] >>
  ‘CL_iotaRec_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env)
      env d (CL_Expr_app v h') = CL_FueledM_pure NONE’ by
    metis_tac [CL_Cached_iotaRec_none_of_target] >>
  ‘k - LENGTH (CL_Expr_getAppArgs v) = SUC (k - LENGTH (CL_Expr_getAppArgs (CL_Expr_app v h')))’ by
    decide_tac >>
  qpat_x_assum ‘!v. CL_Expr_getAppFn v = h ==> _’
    (qspec_then ‘CL_Expr_app v h'’ mp_tac) >>
  simp [discC4_pure_bind, CL_Expr_mkAppN_def] >>
  fs [LENGTH] >> decide_tac
QED

(* Lean: ConLeche.Cached.whnfAppW_stuck  Verify_Cached_DiscC4.lean:224 *)
Theorem CL_Cached_whnfAppW_stuck:
  !(eager:bool) (env:CL_Env) (d:num) (h:CL_Expr).
    CL_Cached_isStuckHeadC h ==>
    (!(L:CL_Expr list).
       CL_whnfAppW_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env) env d h L =
         (case CL_Cached_iotaTarget env h of
            SOME (k:num) =>
                (if k <= LENGTH L then
                   CL_FueledM_bind
                     (CL_iotaRec_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env)
                        env
                        d
                        (CL_Expr_mkAppN h (TAKE k L)))
                     (CL_Cached_whnfStuckTail h L k)
                 else
                   CL_FueledM_pure (CL_WhnfStep_done (CL_Expr_mkAppN h L)))
          | NONE => CL_FueledM_pure (CL_WhnfStep_done (CL_Expr_mkAppN h L))))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >>
  drule_then assume_tac CL_Cached_isStuckHeadC_getAppArgs >>
  drule_then assume_tac CL_Cached_isStuckHeadC_getAppFn >>
  Cases_on `CL_Cached_iotaTarget env h` >> simp []
  >- (
    qspecl_then [‘eager’, ‘env’, ‘d’, ‘h’] mp_tac CL_Cached_whnfAppW_noIota >>
    simp [] >> disch_then (qspecl_then [‘L’, ‘h’] mp_tac) >> simp []) >>
  Cases_on `x <= LENGTH L` >> simp []
  >- (
    ‘0 < x’ by metis_tac [CL_Cached_iotaTarget_pos] >>
    qspecl_then [‘eager’, ‘env’, ‘d’, ‘h’] mp_tac CL_Cached_whnfAppW_iota >>
    simp [] >> disch_then (qspecl_then [‘L’, ‘h’] mp_tac) >> simp [] >>
    disch_then SUBST1_TAC >> AP_TERM_TAC >> simp [FUN_EQ_THM] >>
    Cases >> simp [CL_Cached_whnfStuckTail_def]) >>
  qspecl_then [‘eager’, ‘env’, ‘d’, ‘h’] mp_tac CL_Cached_whnfAppW_noIota >>
  simp [] >> disch_then (qspecl_then [‘L’, ‘h’] mp_tac) >> simp []
QED
