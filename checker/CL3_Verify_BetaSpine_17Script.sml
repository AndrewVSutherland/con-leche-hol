Theory CL3_Verify_BetaSpine_17
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3PairM CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3TeleS CL_T3Triple CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BetaSpine_1
  CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5
  CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9
  CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13
  CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.betaPeelW_atF  Verify_BetaSpine.lean:427 *)
Theorem CL_betaPeelW_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (FF:num) (xs:CL_Expr list) (t:CL_Expr) (acc:CL_Expr list).
    CL_betaPeelW_FueledM mode (CL_fueledFns mode eager env) env d t acc xs FF =
      CL_betaPeelW_CheckM mode (CL_pureFns mode eager env FF) env d t acc xs
Proof
  rpt gen_tac >> qid_spec_tac ‘acc’ >> qid_spec_tac ‘t’ >>
  Induct_on ‘xs’ >-
    simp [CL_betaPeelW_FueledM_def, CL_betaPeelW_CheckM_def,
          CL_FueledM_pure_def] >>
  rpt gen_tac >> Cases_on ‘t’ >>
  simp [CL_betaPeelW_FueledM_def, CL_betaPeelW_CheckM_def,
        CL_FueledM_pure_def]
QED
