Theory CL3_Verify_BetaSpine_25
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3PairM CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3TeleS CL_T3Triple CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BetaSpine_1
  CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5
  CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9
  CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13
  CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16 CL3_Verify_BetaSpine_17
  CL3_Verify_BetaSpine_18 CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20 CL3_Verify_BetaSpine_21
  CL3_Verify_BetaSpine_22 CL3_Verify_BetaSpine_23
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.betaPeel_ksound  Verify_BetaSpine.lean:850 *)
Theorem CL_betaPeel_ksound:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except).
    (!(a0:CL_Expr). CL_FueledM_ok (k a0)) ==>
    CL_KSound mode eager env c d k ==>
    (!(xs:CL_Expr list) (t:CL_Expr) (acc:CL_Expr list) (res:CL_Expr) (FF:num).
       CL_betaPeel_CheckM mode (CL_pureFns mode eager env FF) env d (\(e:CL_Expr). k e FF) t acc xs =
         CL_Except_ok res ==>
       (?(F':num).
          CL_betaPeel_CheckM mode (CL_pureFns mode eager env F') env d
            (\(x:CL_Expr). CL_whnfCore mode eager env F' d x c)
            t
            acc
            xs =
            CL_Except_ok res))
Proof
  rpt gen_tac >> disch_tac >> simp [CL_KSound_def] >> disch_tac >>
  Induct_on `xs`
  >- (simp [CL_betaPeel_nil_CheckM] >> metis_tac []) >>
  rpt gen_tac >>
  Cases_on `?ty body. t = CL_Expr_lam ty body`
  >- (fs [] >> gvs [CL_betaPeel_lam_CheckM, CL_betaPeelLam_CheckM_def] >>
      metis_tac []) >>
  fs [CL_betaPeel_ne_lam_CheckM] >> metis_tac []
QED
