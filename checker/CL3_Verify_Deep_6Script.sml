Theory CL3_Verify_Deep_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_Core CLT_Kernel_Expr CLT_Kernel_Name CL_Verify_Shift_1 CLT_Kernel_PropRead CLT3_Kernel_CoreDefs
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Deep_1 CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4
  CL3_Verify_Deep_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.projCertAt_shift  Verify_Deep.lean:1074 *)
Theorem CL_projCertAt_shift:
  !(env:CL_Env) (p:num) (v:bool) (c:CL_Name) (args:CL_Expr list).
    CL_projCertAt env v c (MAP (CL_Expr_shiftFrom p) args) <=> CL_projCertAt env v c args
Proof
  simp [CL_projCertAt_def, CL_projCert_def, CL_teleArityOk_def]
QED
