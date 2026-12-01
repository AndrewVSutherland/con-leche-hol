Theory CL3_Verify_InferLemmas_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Env CLT3_Kernel_Core CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Kernel_CoreDefs CLT_Kernel_Level CLT_Kernel_ExprOps CLT_Kernel_PropRead CL3_Kernel_TypeChecker_1
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.iotaRec_arity  Verify_InferLemmas.lean:670 *)
Theorem CL_iotaRec_arity:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (e:CL_Expr) (eout:CL_Expr) (c:CL_Name) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
    CL_iotaRecFueled mode eager env fuel d e = CL_Except_ok (SOME eout) ==>
    CL_Expr_getAppFn e = CL_Expr_const c us ==>
    CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
    IS_SOME (CL_Expr_peelPis (mI + 1) cv.type)
Proof
  rpt strip_tac >>
  CCONTR_TAC >>
  fs [CL_iotaRecFueled_def, CL_iotaRec_CheckM_def]
QED
