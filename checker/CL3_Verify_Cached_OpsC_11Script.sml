Theory CL3_Verify_Cached_OpsC_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Verify_Cached_Erase_1
  CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2
  CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6
  CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.abstract1C_spec  Verify_Cached_OpsC.lean:720 *)
Theorem CL_Expr_abstract1C_spec:
  !(e:CL_Expr) (d:num) (k:num). CL_Expr_abstract1C e d k = CL_Expr_abstract1 e d k
Proof
  rw [CL_Expr_abstract1C_def, CL_Expr_abstract1P_spec] >>
  metis_tac [CL_Expr_fvarB_le, CL_Expr_abstract1_eq_self]
QED
