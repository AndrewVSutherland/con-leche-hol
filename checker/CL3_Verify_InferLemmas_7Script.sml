Theory CL3_Verify_InferLemmas_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Env
  CL3_Kernel_TypeChecker_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
  CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.iotaIndexOk_inv  Verify_InferLemmas.lean:875 *)
Theorem CL_iotaIndexOk_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (mI:num) (rP:num) (cnP:num) (tyCtor:CL_Expr) (margs:CL_Expr list) (idx:CL_Expr list).
    CL_iotaIndexOkFueled mode eager env fuel d mI rP cnP tyCtor margs idx = CL_Except_ok T ==>
    mI <> rP ==>
    (?(residual:CL_Expr).
       CL_piResidual tyCtor margs = SOME residual /\
       CL_defEqListFueled mode eager env fuel d (DROP cnP (CL_Expr_getAppArgs residual)) idx =
         CL_Except_ok T)
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  Cases_on ‘CL_piResidual tyCtor margs’ >>
  gvs [CL_iotaIndexOkFueled_def, CL_iotaIndexOk_CheckM_def,
       CL_defEqListFueled_def]
QED
