Theory CL3_Verify_BetaSpine_26
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_Env CL_Verify_InferLemmas_1
  CLT_Kernel_Env CLT3_Kernel_Core CL3_Kernel_TypeChecker_1 CL3_Verify_Mono_1 CL3_Verify_Mono_2
  CL3_Verify_Mono_3 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4
  CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8
  CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12
  CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16
  CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18 CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20
  CL3_Verify_BetaSpine_21 CL3_Verify_BetaSpine_22 CL3_Verify_BetaSpine_23 CL3_Verify_BetaSpine_24
  CL3_Verify_BetaSpine_25 CL3_Verify_BetaSpine_27
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.whnfCoreStepM_sound  Verify_BetaSpine.lean:890 *)
Theorem CL_whnfCoreStepM_sound:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except).
    (!(a0:CL_Expr). CL_FueledM_ok (k a0)) ==>
    CL_KSound mode eager env c d k ==>
    (!(e:CL_Expr) (res:CL_Expr) (FF:num).
       CL_whnfCoreStepM_CheckM mode (CL_pureFns mode eager env FF) env c d (\(x:CL_Expr). k x FF) e =
         CL_Except_ok res ==>
       (?(F':num). CL_whnfCoreBody_CheckM mode (CL_pureFns mode eager env F') env c d e = CL_Except_ok res))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> Cases_on `e` >>
  simp [CL_whnfCoreStepM_CheckM_def, CL_whnfCore_def, CL_whnf_def] >>
  TRY (qexists_tac `0` >> simp [CL_whnfCoreBody_CheckM_def] >> NO_TAC)
  >~ [`CL_Expr_letE _ _ _`] >-
    (simp [CL_whnfCoreBody_CheckM_def, CL_whnfCore_def] >>
     fs [CL_KSound_def] >> metis_tac [])
  >~ [`CL_Expr_app _ _`] >-
    (rename1 `CL_whnfCoreBody_CheckM _ _ _ _ _ (CL_Expr_app fnn arg) = _` >>
     simp [Once CL_Except_bind_ok] >> rpt strip_tac >>
     rename1 `CL_whnfApp_CheckM _ _ _ _ _ vh _ = _` >>
     mp_tac (Q.SPECL [`mode`, `eager`, `env`, `c`, `d`, `k`] CL_whnfApp_ksound) >>
     impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`CL_Expr_getAppArgs (CL_Expr_app fnn arg)`, `vh`, `res`, `FF`] mp_tac) >>
     simp [] >> strip_tac >>
     drule CL_whnfApp_sound >> disch_then drule >>
     simp [CL_Expr_mkAppN_getApp] >> strip_tac >>
     rename1 `CL_whnfCore _ _ _ fuel _ (CL_Expr_app fnn arg) _ = _` >>
     Cases_on `fuel` >- fs [CL_whnfCore_zero] >>
     qexists_tac `n` >> ONCE_REWRITE_TAC [GSYM CL_whnfCore_succ] >> fs [ADD1])
  >~ [`CL_Expr_proj _ _ _`] >-
    (Cases_on `c` >>
     simp [CL_whnfCoreBody_CheckM_def, CL_whnfCore_def, CL_whnf_def, CL_Except_bind_ok] >>
     rpt strip_tac >> rename1 `CL_reduceProjCore_CheckM _ _ _ _ _ _ w = CL_Except_ok opt` >>
     Cases_on `opt` >> gvs [] >>
     TRY (qexistsl_tac [`FF`, `w`] >> simp [] >> qexists_tac `NONE` >> simp [] >> NO_TAC) >>
     fs [CL_KSound_def] >>
     qpat_x_assum `!G e v. k e G = _ ==> _` (drule_then strip_assume_tac) >>
     `FF <= MAX FF M /\ M <= MAX FF M` by simp [MAX_LE] >>
     rename1 `CL_reduceProjCore_CheckM _ _ _ _ _ _ _ = CL_Except_ok (SOME reduct)` >>
     qexistsl_tac [`MAX FF M`, `w`] >>
     (conj_tac >-
        metis_tac [CL_whnfCore_mono, CL_whnf_mono] >>
      qexists_tac `SOME reduct` >> simp [] >>
      metis_tac [CL_whnfCore_mono, CL_reduceProjCore_mono]))
QED

(* Lean: ConLeche.whnfApp_run  Verify_BetaSpine.lean:969 *)
Theorem CL_whnfApp_run:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (FF:num) (kF:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (xs:CL_Expr list) (v:CL_Expr).
    CL_whnfApp_CheckM mode (CL_pureFns mode eager env FF) env d kF v xs =
      CL_Except_bind (CL_whnfAppW_CheckM mode (CL_pureFns mode eager env FF) env d v xs)
        (CL_WhnfStep_run_CheckM kF)
Proof
  ntac 6 gen_tac >> Induct_on `xs` >-
    simp [CL_whnfApp_nil_CheckM, CL_whnfAppW_nil_CheckM,
          CL_Except_bind_simps, CL_WhnfStep_run_CheckM_def] >>
  rpt gen_tac >> Cases_on `?ty body. v = CL_Expr_lam ty body` >-
    (gvs [CL_whnfApp_lam_CheckM, CL_whnfAppW_lam_CheckM,
          CL_whnfAppLam_CheckM_def, CL_betaPeel_run]) >>
  fs [] >> simp [CL_whnfApp_ne_lam_CheckM, CL_whnfAppW_ne_lam_CheckM,
                 CL_whnfAppIota_CheckM_def] >>
  Cases_on `CL_iotaRec_CheckM mode (CL_pureFns mode eager env FF) env d (CL_Expr_app v h)` >>
  simp [CL_Except_bind_simps] >>
  rename1 `_ = CL_Except_ok opt` >> Cases_on `opt` >>
  simp [CL_Except_bind_simps, CL_WhnfStep_run_CheckM_def]
QED
