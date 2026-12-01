Theory CL3_Verify_BetaSpine_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3PairM CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3TeleS CL_T3Triple CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BetaSpine_1
  CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5
  CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9
  CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.appStep_atF  Verify_BetaSpine.lean:338 *)
Theorem CL_appStep_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except).
    (!(a0:CL_Expr). CL_FueledM_ok (k a0)) ==>
    (!(kF:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (FF:num).
       (!(e:CL_Expr). k e FF = kF e) ==>
       (!(w:CL_Expr) (a:CL_Expr).
          CL_appStep_FueledM mode (CL_fueledFns mode eager env) env d k w a FF =
            CL_appStep_CheckM mode (CL_pureFns mode eager env FF) env d kF w a))
Proof
  rpt strip_tac >> Cases_on `w` >>
  simp [CL_appStep_FueledM_def, CL_appStep_CheckM_def,
        CL_FueledM_bind_def, CL_iotaRec_atF] >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> Cases >>
  simp [CL_FueledM_pure_def]
QED
