Theory CL3_Verify_BetaSpine_27
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3PairM CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3TeleS CL_T3Triple CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_3
  CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_11
  CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_19
  CL3_Verify_BetaSpine_21 CL3_Verify_BetaSpine_23 CL3_Verify_BetaSpine_25
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.betaPeel_run  Verify_BetaSpine.lean:996 *)
Theorem CL_betaPeel_run:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (FF:num) (kF:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (xs:CL_Expr list) (t:CL_Expr) (acc:CL_Expr list).
    CL_betaPeel_CheckM mode (CL_pureFns mode eager env FF) env d kF t acc xs =
      CL_Except_bind (CL_betaPeelW_CheckM mode (CL_pureFns mode eager env FF) env d t acc xs)
        (CL_WhnfStep_run_CheckM kF)
Proof
  ntac 6 gen_tac >> Induct_on `xs` >-
    simp [CL_betaPeel_nil_CheckM, CL_betaPeelW_nil_CheckM,
          CL_Except_bind_simps, CL_WhnfStep_run_CheckM_def] >>
  rpt gen_tac >>
  Cases_on `?ty body. t = CL_Expr_lam ty body` >-
    (pop_assum strip_assume_tac >> gvs [CL_betaPeel_lam_CheckM, CL_betaPeelW_lam_CheckM,
                    CL_betaPeelLam_CheckM_def] >> first_x_assum ACCEPT_TAC) >>
  `!ty body. t <> CL_Expr_lam ty body` by metis_tac [] >>
  simp [CL_betaPeel_ne_lam_CheckM, CL_betaPeelW_ne_lam_CheckM,
        CL_Except_bind_simps, CL_WhnfStep_run_CheckM_def]
QED
