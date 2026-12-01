Theory CL3_Verify_Cached_DiscC5_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Level CLT_Kernel_Expr CLT3_Kernel_Env CLT3_Kernel_Core CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3
  CL3_Verify_Cached_DiscC5_1 CL3_Verify_Cached_DiscC5_2 CL3_Verify_Cached_DiscC5_3 CL3_Verify_Cached_DiscC5_4
  CL3_Verify_Cached_DiscC5_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.quickDefEq_self  Verify_Cached_DiscC5.lean:352 *)
Theorem CL_Cached_quickDefEq_self_CheckM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_CheckM) (d:num) (a:CL_Expr) (b:CL_Expr).
    a = b ==> CL_quickDefEq_CheckM mode r d a b = CL_Except_ok (SOME T)
Proof
  simp [CL_quickDefEq_CheckM_def]
QED

Theorem CL_Cached_quickDefEq_self_CheckCM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_CheckCM) (d:num) (a:CL_Expr) (b:CL_Expr).
    a = b ==> CL_quickDefEq_CheckCM mode r d a b = CL_StateT_pure (SOME T)
Proof
  simp [CL_quickDefEq_CheckCM_def]
QED
