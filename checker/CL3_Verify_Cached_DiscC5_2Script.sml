Theory CL3_Verify_Cached_DiscC5_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Cached_CoreC CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_FEnv CLT_Kernel_CoreDefs CLT_Kernel_ExprOps
  CL3_Kernel_CoreDefs_1 CL3_Verify_EnvBound_1 CL3_Verify_Cached_DiscC5_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.ctorHeadAgainstC_eq  Verify_Cached_DiscC5.lean:142 *)
Theorem CL_Cached_ctorHeadAgainstC_eq:
  !(env:CL_Env) (c:CL_Name) (w:CL_Expr).
    CL_Cached_ctorHeadAgainstC (CL_mkFEnv env) c w = CL_ctorHeadAgainst env c w
Proof
  rpt gen_tac >>
  Cases_on `CL_Expr_getAppFn w` >>
  simp [CL_Cached_ctorHeadAgainstC_def, CL_ctorHeadAgainst_def,
        CL_mkFEnv_findQ]
QED
