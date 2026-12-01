Theory CL3_Verify_BetaSpine_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3PairM CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3TeleS CL_T3Triple CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BetaSpine_1
  CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5
  CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9
  CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13
  CL3_Verify_BetaSpine_15
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.whnfApp_atF  Verify_BetaSpine.lean:348 *)
Theorem CL_whnfApp_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except).
    (!(a0:CL_Expr). CL_FueledM_ok (k a0)) ==>
    (!(kF:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (FF:num).
       (!(e:CL_Expr). k e FF = kF e) ==>
       (!(xs:CL_Expr list) (v:CL_Expr).
          CL_whnfApp_FueledM mode (CL_fueledFns mode eager env) env d k v xs FF =
            CL_whnfApp_CheckM mode (CL_pureFns mode eager env FF) env d kF v xs))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Induct_on `xs`
  >- simp [CL_whnfApp_FueledM_def, CL_whnfApp_CheckM_def, CL_FueledM_pure_def] >>
  rpt gen_tac >> Cases_on `v` >>
  ONCE_REWRITE_TAC [CL_whnfApp_FueledM_def, CL_whnfApp_CheckM_def] >>
  simp [CL_FueledM_bind_def, CL_iotaRec_atF] >>
  TRY (irule CL_betaPeel_atF >> simp [] >> NO_TAC) >>
  AP_TERM_TAC >> REWRITE_TAC [FUN_EQ_THM] >>
  qx_gen_tac `opt` >> Cases_on `opt` >> simp []
QED
