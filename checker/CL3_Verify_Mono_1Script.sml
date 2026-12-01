Theory CL3_Verify_Mono_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_Error CLT_Kernel_Env
  CLT_Kernel_Expr CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.MRefines  Verify_Mono.lean:19 *)
Definition CL_MRefines_def:
  (CL_MRefines : (CL_CheckError, 'alpha) CL_Except -> (CL_CheckError, 'alpha) CL_Except -> bool)
    (p:(CL_CheckError, 'alpha) CL_Except)
    (q:(CL_CheckError, 'alpha) CL_Except) <=>
    !(v:'alpha). p = CL_Except_ok v ==> q = CL_Except_ok v
End

(* Lean: ConLeche.MRefines.rfl  Verify_Mono.lean:23 *)
Theorem CL_MRefines_rfl:
  !(p:(CL_CheckError, 'alpha) CL_Except). CL_MRefines p p
Proof
  simp [CL_MRefines_def]
QED
