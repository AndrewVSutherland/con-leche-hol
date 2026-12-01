Theory CL3_Verify_BetaSpine_24
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3PairM CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3TeleS CL_T3Triple CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Mono_1
  CL3_Verify_Mono_2 CL3_Verify_Mono_3 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3
  CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7
  CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11
  CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15
  CL3_Verify_BetaSpine_16 CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18 CL3_Verify_BetaSpine_19
  CL3_Verify_BetaSpine_20 CL3_Verify_BetaSpine_21 CL3_Verify_BetaSpine_22 CL3_Verify_BetaSpine_23
  CL3_Verify_BetaSpine_25
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.whnfApp_ksound  Verify_BetaSpine.lean:796 *)
Theorem CL_whnfApp_ksound:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except).
    (!(a0:CL_Expr). CL_FueledM_ok (k a0)) ==>
    CL_KSound mode eager env c d k ==>
    (!(xs:CL_Expr list) (v:CL_Expr) (res:CL_Expr) (FF:num).
       CL_whnfApp_CheckM mode (CL_pureFns mode eager env FF) env d (\(e:CL_Expr). k e FF) v xs =
         CL_Except_ok res ==>
       (?(F':num).
          CL_whnfApp_CheckM mode (CL_pureFns mode eager env F') env d
            (\(x:CL_Expr). CL_whnfCore mode eager env F' d x c)
            v
            xs =
            CL_Except_ok res))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  Induct_on `xs` >- simp [CL_whnfApp_nil_CheckM] >>
  rpt gen_tac >>
  Cases_on `?ty body. v = CL_Expr_lam ty body`
  >- (gvs [CL_whnfApp_lam_CheckM, CL_whnfAppLam_CheckM_def] >>
      qspecl_then [`mode`, `eager`, `env`, `c`, `d`, `k`] mp_tac
        CL_betaPeel_ksound >>
      impl_tac >- first_assum ACCEPT_TAC >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`xs`, `body`, `[h]`, `res`, `FF`] ACCEPT_TAC)) >>
  fs [CL_whnfApp_ne_lam_CheckM, CL_whnfAppIota_CheckM_def,
      CL_Except_bind_ok] >>
  disch_then (qx_choose_then `o1` strip_assume_tac) >>
  Cases_on `o1` >> fs []
  >- (qpat_x_assum `!v res FF. _ ==> ?F'. _`
        (qspecl_then [`CL_Expr_app v h`, `res`, `FF`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qx_choose_then `FF1` assume_tac) >>
      qexists_tac `MAX FF FF1` >> qexists_tac `NONE` >> conj_tac
      >- (irule CL_iotaRec_mono >> qexists_tac `FF` >> simp [MAX_LE]) >>
      qspecl_then [`mode`, `eager`, `env`, `d`, `xs`, `CL_Expr_app v h`,
                  `FF1`, `MAX FF FF1`, `\e f. CL_whnfCore mode eager env f d e c`]
        mp_tac CL_whnfApp_mono >>
      simp [MAX_LE, CL_FueledM_ok_def] >>
      impl_tac
      >- (rpt strip_tac >> irule CL_whnfCore_mono >>
          qexists_tac `f` >> simp []) >>
      disch_then (qspecl_then [`\e. CL_whnfCore mode eager env FF1 d e c`,
                              `\e. CL_whnfCore mode eager env (MAX FF FF1) d e c`]
                              mp_tac) >> simp []) >>
  fs [CL_KSound_def] >>
  qpat_x_assum `!G e v. k e G = _ ==> _`
    (qspecl_then [`FF`, `CL_Expr_mkAppN x xs`, `res`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `FF1` assume_tac) >>
  qexists_tac `MAX FF FF1` >> qexists_tac `SOME x` >> simp [] >> conj_tac
  >- (irule CL_iotaRec_mono >> qexists_tac `FF` >> simp [MAX_LE]) >>
  irule CL_whnfCore_mono >> qexists_tac `FF1` >> simp [MAX_LE]
QED
