Theory CL3_Verify_Cached_DiscC2_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_Core CLT_Kernel_Expr CLT_Kernel_Name CLT3_Cached_CoreC CLT3_Kernel_FEnv CLT3_Kernel_CoreDefs
  CL3_Verify_EnvBound_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_DiscC2_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.projCertAtF_mkFEnv  Verify_Cached_DiscC2.lean:75 *)
Theorem CL_Cached_projCertAtF_mkFEnv:
  !(env:CL_Env) (v:bool) (c:CL_Name) (args:CL_Expr list).
    CL_Cached_projCertAtF (CL_mkFEnv env) v c args <=> CL_projCertAt env v c args
Proof
  simp [CL_Cached_projCertAtF_def, CL_projCertAt_def,
        CL_Cached_projCertF_def, CL_projCert_def, CL_mkFEnv_findQ]
QED
