Theory CL3_Verify_Fueled_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.FueledM  Verify_Fueled.lean:30 *)
(* erased: type abbreviation: unfolded at each use *)

(* Lean: ConLeche.FueledM.instMonad  Verify_Fueled.lean:37 *)
(* erased: no instance constants; pure/bind = CL_FueledM_pure/CL_FueledM_bind (CL_T3Lemmas) *)

(* Lean: ConLeche.FueledM.instMonadExceptOfCheckError  Verify_Fueled.lean:52 *)
(* erased: throw = CL_FueledM_throw (CL_T3Lemmas); the tryCatch stub is never used (bodies never catch), no constant *)
