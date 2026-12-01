Theory CL3_Verify_BetaSpine_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3PairM CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4
  CL3_Verify_Fueled_5 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3
  CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7
  CL3_Verify_BetaSpine_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.whnfAppW  Verify_BetaSpine.lean:204 *)
Definition CL_whnfAppW_CheckM_def:
  (CL_whnfAppW_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr list -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (v:CL_Expr)
    [] =
    CL_Except_ok (CL_WhnfStep_done v) /\
  (CL_whnfAppW_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_Expr list -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (v:CL_Expr)
    ((a:CL_Expr) :: (rest:CL_Expr list)) =
    (case v of
       CL_Expr_lam _ body => CL_betaPeelW_CheckM mode r env depth body [a] rest
     | (v1:CL_Expr) =>
           CL_Except_bind (CL_iotaRec_CheckM mode r env depth (CL_Expr_app v1 a)) (\(r1:CL_Expr option).
           case r1 of
             SOME (e'':CL_Expr) => CL_Except_ok (CL_WhnfStep_cont (CL_Expr_mkAppN e'' rest))
           | NONE => CL_whnfAppW_CheckM mode r env depth (CL_Expr_app v1 a) rest))
End

Definition CL_whnfAppW_FueledM_def:
  (CL_whnfAppW_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr list -> num -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (v:CL_Expr)
    [] =
    CL_FueledM_pure (CL_WhnfStep_done v) /\
  (CL_whnfAppW_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_Expr list -> num -> (CL_CheckError, CL_WhnfStep) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (v:CL_Expr)
    ((a:CL_Expr) :: (rest:CL_Expr list)) =
    (case v of
       CL_Expr_lam _ body => CL_betaPeelW_FueledM mode r env depth body [a] rest
     | (v1:CL_Expr) =>
           CL_FueledM_bind (CL_iotaRec_FueledM mode r env depth (CL_Expr_app v1 a))
             (\(r1:CL_Expr option).
                case r1 of
                  SOME (e'':CL_Expr) => CL_FueledM_pure (CL_WhnfStep_cont (CL_Expr_mkAppN e'' rest))
                | NONE => CL_whnfAppW_FueledM mode r env depth (CL_Expr_app v1 a) rest))
End
