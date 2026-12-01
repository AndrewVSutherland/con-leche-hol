Theory CL3_Verify_InferIOLeaves_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_Env CLT_Verify_EnvWF CLT_Verify_Shift
  CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Kernel_CoreIO_1 CL3_Kernel_TypeChecker_1 CL3_Verify_InferIOLeaves_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.inferTypeIO_WScoped  Verify_InferIOLeaves.lean:146 *)
Theorem CL_inferTypeIO_WScoped:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d:num) (e:CL_Expr) (t:CL_Expr).
       CL_inferTypeIO mode eager env fuel d e = CL_Except_ok t ==>
       CL_Expr_WScoped d e ==>
       CL_Expr_WScoped d t)
Proof
  PURE_REWRITE_TAC [CL_inferTypeIO_on] >>
  ACCEPT_TAC CL_inferTypeCoreIO_WScoped
QED
