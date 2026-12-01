Theory CL3_Model_Tiers_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_ExprOps
  CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Shift CLT_Verify_Denote
  CLT_Verify_InferLeaves CL3_Kernel_TypeChecker_1 CL3_Model_Tiers_1 CL3_Model_Tiers_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.acceptedReads_of  Model_Tiers.lean:343 *)
Theorem CL_Model_acceptedReads_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (FF:num) (d:num) (e:CL_Expr) (t:CL_Expr).
          CL_inferTypeCore CL_CheckMode_verified F env FF d e = CL_Except_ok t ==>
          CL_Expr_WScoped d e ==>
          CL_Expr_looseBVarsBounded 0 e ==>
          CL_Expr_LeavesBounded e ==>
          (?(ea:CL_Term_Term). CL_Verify_denote m env phi d e = SOME ea)))
Proof
  ACCEPT_TAC CL_Model_acceptedReads_aux
QED
