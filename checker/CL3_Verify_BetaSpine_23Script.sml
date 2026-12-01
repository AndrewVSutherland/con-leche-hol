Theory CL3_Verify_BetaSpine_23
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3PairM CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_5
  CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_13
  CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_21
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.KSound  Verify_BetaSpine.lean:788 *)
Definition CL_KSound_def:
  (CL_KSound : CL_CheckMode -> bool -> CL_Env -> bool -> num -> (CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> bool)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (c:bool)
    (d:num)
    (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) <=>
    !(G:num) (e:CL_Expr) (v:CL_Expr).
      k e G = CL_Except_ok v ==> (?(M:num). CL_whnfCore mode eager env M d e c = CL_Except_ok v)
End
