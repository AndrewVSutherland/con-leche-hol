Theory CL3_Verify_Cached_DiscC2_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Cached_StateC CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_FEnv CLT_Kernel_ExprOps
  CL3_Verify_EnvBound_1 CL3_Verify_Cached_DiscC2_1 CL3_Verify_Cached_DiscC2_2 CL3_Verify_Cached_DiscC2_3
  CL3_Verify_Cached_DiscC2_4 CL3_Verify_Cached_DiscC2_5 CL3_Verify_Cached_DiscC2_6 CL3_Verify_Cached_DiscC2_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.etaCtorPartialC_eq  Verify_Cached_DiscC2.lean:322 *)
Theorem CL_Cached_etaCtorPartialC_eq:
  !(env:CL_Env) (e:CL_Expr). CL_Cached_etaCtorPartialC (CL_mkFEnv env) e = CL_etaCtorPartial env e
Proof
  simp [CL_Cached_etaCtorPartialC_def, CL_etaCtorPartial_def,
        CL_mkFEnv_findQ, CL_mkFEnv_findTableQ]
QED
