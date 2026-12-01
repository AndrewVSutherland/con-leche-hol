Theory CL3_Verify_BetaSpine_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3PairM CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4
  CL3_Verify_Fueled_5 CL3_Verify_BetaSpine_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.betaPeel  Verify_BetaSpine.lean:95 *)
Definition CL_betaPeel_CheckM_def:
  (CL_betaPeel_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> CL_Expr list -> CL_Expr list -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (t:CL_Expr)
    (acc:CL_Expr list)
    [] =
    k (CL_Expr_instantiateList t acc 0) /\
  (CL_betaPeel_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> (CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> CL_Expr list -> CL_Expr list -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (k:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (t:CL_Expr)
    (acc:CL_Expr list)
    ((a:CL_Expr) :: (rest:CL_Expr list)) =
    (case t of
       CL_Expr_lam _ body => CL_betaPeel_CheckM mode r env depth k body (a :: acc) rest
     | (t1:CL_Expr) => k (CL_Expr_mkAppN (CL_Expr_instantiateList t1 acc 0) (a :: rest)))
End

Definition CL_betaPeel_FueledM_def:
  (CL_betaPeel_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> (CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (t:CL_Expr)
    (acc:CL_Expr list)
    [] =
    k (CL_Expr_instantiateList t acc 0) /\
  (CL_betaPeel_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> (CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except) -> CL_Expr -> CL_Expr list -> CL_Expr list -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (t:CL_Expr)
    (acc:CL_Expr list)
    ((a:CL_Expr) :: (rest:CL_Expr list)) =
    (case t of
       CL_Expr_lam _ body => CL_betaPeel_FueledM mode r env depth k body (a :: acc) rest
     | (t1:CL_Expr) => k (CL_Expr_mkAppN (CL_Expr_instantiateList t1 acc 0) (a :: rest)))
End
