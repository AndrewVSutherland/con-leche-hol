Theory CL3_Verify_Cached_BridgeCS1_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_TrustAxioms CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs
  CLT_Verify_Shift CL3_Verify_Cached_BridgeCS1_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.wscoped_reduceCertVar  Verify_Cached_BridgeCS1.lean:53 *)
Theorem CL_Cached_wscoped_reduceCertVar:
  !(c:CL_Name). CL_Expr_WScoped 1 (CL_reduceCertVar c)
Proof
  simp [CL_reduceCertVar_def, CL_Expr_WScoped_def, CL_reduceElemTy_def] >>
  rw [CL_Expr_WScoped_def]
QED
