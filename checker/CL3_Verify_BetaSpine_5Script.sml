Theory CL3_Verify_BetaSpine_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3PairM CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3TeleS CL_T3Triple CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2
  CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.whnfAppLam  Verify_BetaSpine.lean:125 *)
Definition CL_whnfAppLam_CheckM_def:
  (CL_whnfAppLam_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> CL_Expr -> CL_Expr list -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (body:CL_Expr)
    (a:CL_Expr)
    (rest:CL_Expr list) =
    CL_betaPeel_CheckM mode r env depth k body [a] rest
End

Definition CL_whnfAppLam_FueledM_def:
  (CL_whnfAppLam_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> (CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> CL_Expr -> CL_Expr list -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (body:CL_Expr)
    (a:CL_Expr)
    (rest:CL_Expr list) =
    CL_betaPeel_FueledM mode r env depth k body [a] rest
End
