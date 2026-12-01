Theory CL3_Verify_BetaSpine_20
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3PairM CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3TeleS CL_T3Triple CL_Verify_InferLemmas_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_Mono_1 CL3_Verify_Mono_2 CL3_Verify_Mono_3 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2
  CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6
  CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10
  CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14
  CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16 CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18
  CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_21
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem spine20_core_fueled[local]:
  !mode eager env d c x.
    CL_FueledM_ok (\f. CL_whnfCore mode eager env f d x c)
Proof
  simp [CL_FueledM_ok_def] >> metis_tac [CL_whnfCore_mono]
QED

Theorem spine20_step_mono[local]:
  !mode eager env d c w a f g res.
    f <= g /\
    CL_appStep_CheckM mode (CL_pureFns mode eager env f) env d
      (\x. CL_whnfCore mode eager env f d x c) w a = CL_Except_ok res ==>
    CL_appStep_CheckM mode (CL_pureFns mode eager env g) env d
      (\x. CL_whnfCore mode eager env g d x c) w a = CL_Except_ok res
Proof
  rpt gen_tac >>
  qspecl_then [`mode`, `eager`, `env`, `d`, `w`, `a`, `f`, `g`,
               `\x f. CL_whnfCore mode eager env f d x c`] mp_tac CL_appStep_mono >>
  simp [spine20_core_fueled] >>
  disch_then (qspecl_then [`\x. CL_whnfCore mode eager env f d x c`,
                          `\x. CL_whnfCore mode eager env g d x c`] mp_tac) >>
  simp []
QED

Theorem spine20_peel_mono[local]:
  !mode eager env d c xs acc t f g res.
    f <= g /\
    CL_betaPeel_CheckM mode (CL_pureFns mode eager env f) env d
      (\x. CL_whnfCore mode eager env f d x c) t acc xs = CL_Except_ok res ==>
    CL_betaPeel_CheckM mode (CL_pureFns mode eager env g) env d
      (\x. CL_whnfCore mode eager env g d x c) t acc xs = CL_Except_ok res
Proof
  rpt gen_tac >>
  qspecl_then [`mode`, `eager`, `env`, `d`, `xs`, `acc`, `t`, `f`, `g`,
               `\x f. CL_whnfCore mode eager env f d x c`] mp_tac CL_betaPeel_mono >>
  simp [spine20_core_fueled] >>
  disch_then (qspecl_then [`\x. CL_whnfCore mode eager env f d x c`,
                          `\x. CL_whnfCore mode eager env g d x c`] mp_tac) >>
  simp []
QED

Theorem spine20_app_mono[local]:
  !mode eager env d c xs v f g res.
    f <= g /\
    CL_whnfApp_CheckM mode (CL_pureFns mode eager env f) env d
      (\x. CL_whnfCore mode eager env f d x c) v xs = CL_Except_ok res ==>
    CL_whnfApp_CheckM mode (CL_pureFns mode eager env g) env d
      (\x. CL_whnfCore mode eager env g d x c) v xs = CL_Except_ok res
Proof
  rpt gen_tac >>
  qspecl_then [`mode`, `eager`, `env`, `d`, `xs`, `v`, `f`, `g`,
               `\x f. CL_whnfCore mode eager env f d x c`] mp_tac CL_whnfApp_mono >>
  simp [spine20_core_fueled] >>
  disch_then (qspecl_then [`\x. CL_whnfCore mode eager env f d x c`,
                          `\x. CL_whnfCore mode eager env g d x c`] mp_tac) >>
  simp []
QED

Theorem spine20_nonlam_step[local]:
  !mode r env d k v a.
    (!ty b. v <> CL_Expr_lam ty b) ==>
    CL_appStep_CheckM mode r env d k v a =
    CL_Except_bind (CL_iotaRec_CheckM mode r env d (CL_Expr_app v a))
      (\o1. case o1 of NONE => CL_Except_ok (CL_Expr_app v a) | SOME e => k e)
Proof
  rpt gen_tac >> Cases_on `v` >> simp [CL_appStep_CheckM_def]
QED

(* Lean: ConLeche.whnfApp_snoc  Verify_BetaSpine.lean:573 *)
Theorem CL_whnfApp_snoc:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (xs:CL_Expr list) (v:CL_Expr) (a:CL_Expr) (FF:num) (vres:CL_Expr).
    CL_whnfApp_CheckM mode (CL_pureFns mode eager env FF) env d
      (\(x:CL_Expr). CL_whnfCore mode eager env FF d x c)
      v
      (xs ++ [a]) =
      CL_Except_ok vres ==>
    (?(F':num) (w:CL_Expr).
       CL_whnfApp_CheckM mode (CL_pureFns mode eager env F') env d
         (\(x:CL_Expr). CL_whnfCore mode eager env F' d x c)
         v
         xs =
         CL_Except_ok w /\
       CL_appStep_CheckM mode (CL_pureFns mode eager env F') env d
         (\(x:CL_Expr). CL_whnfCore mode eager env F' d x c)
         w
         a =
         CL_Except_ok vres)
Proof
  rpt gen_tac >> qid_spec_tac `vres` >> qid_spec_tac `FF` >>
  qid_spec_tac `a` >> qid_spec_tac `v` >> Induct_on `xs`
  >- (rpt gen_tac >> simp [] >>
      Cases_on `?ty body. v = CL_Expr_lam ty body`
      >- (gvs [CL_whnfApp_lam_CheckM, CL_whnfAppLam_CheckM_def,
               CL_betaPeel_nil_CheckM, CL_instList_single] >>
          strip_tac >> qexistsl_tac [`FF`, `CL_Expr_lam ty body`] >>
          simp [CL_whnfApp_nil_CheckM, CL_appStep_CheckM_def]) >>
      fs [NOT_EXISTS_THM] >>
      simp [CL_whnfApp_ne_lam_CheckM, CL_whnfAppIota_CheckM_def,
            CL_Except_bind_ok] >>
      disch_then (qx_choose_then `reduct` strip_assume_tac) >> qexistsl_tac [`FF`, `v`] >>
      Cases_on `reduct` >>
      gvs [CL_whnfApp_nil_CheckM, spine20_nonlam_step, CL_ok_bind, CL_Expr_mkAppN_def]) >>
  rpt gen_tac >> simp [] >>
  Cases_on `?ty body. v = CL_Expr_lam ty body`
  >- (gvs [CL_whnfApp_lam_CheckM, CL_whnfAppLam_CheckM_def] >>
      strip_tac >> drule CL_betaPeel_snoc >> strip_tac >>
      qexistsl_tac [`MAX FF F'`, `w`] >>
      simp [CL_whnfApp_lam_CheckM, CL_whnfAppLam_CheckM_def] >>
      conj_tac >- (irule spine20_peel_mono >> qexists_tac `F'` >> simp [MAX_LE]) >>
      irule spine20_step_mono >> qexists_tac `F'` >> simp [MAX_LE]) >>
  fs [NOT_EXISTS_THM] >>
  simp [CL_whnfApp_ne_lam_CheckM, CL_whnfAppIota_CheckM_def,
        CL_Except_bind_ok] >>
  disch_then (qx_choose_then `reduct` strip_assume_tac) >> Cases_on `reduct` >> gvs []
  >- (first_x_assum drule >> strip_tac >>
      qexistsl_tac [`MAX FF F'`, `w`] >>
      simp [CL_whnfApp_ne_lam_CheckM, CL_whnfAppIota_CheckM_def] >>
      `CL_iotaRec_CheckM mode (CL_pureFns mode eager env (MAX FF F')) env d
         (CL_Expr_app v h) = CL_Except_ok NONE`
         by (irule CL_iotaRec_mono >> qexists_tac `FF` >> simp [MAX_LE]) >>
      simp [CL_ok_bind] >>
      conj_tac >- (irule spine20_app_mono >> qexists_tac `F'` >> simp [MAX_LE]) >>
      irule spine20_step_mono >> qexists_tac `F'` >> simp [MAX_LE]) >>
  fs [CL_Expr_mkAppN_append_one] >> drule CL_whnfCore_app_split >> strip_tac >>
  qexistsl_tac [`FF`, `w`] >> simp [CL_ok_bind] >>
  conj_tac >- (irule CL_whnfCore_mono >> qexists_tac `G` >> simp [] >> decide_tac) >>
  irule spine20_step_mono >> qexists_tac `G` >> simp [] >> decide_tac
QED
