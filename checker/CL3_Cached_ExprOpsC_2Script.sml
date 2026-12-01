Theory CL3_Cached_ExprOpsC_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Kernel_Expr CLT3_Kernel_ExprOps
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT_Kernel_Level CL3_Cached_ExprOpsC_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.allLevelParamsDefinedP_cut  Cached_ExprOpsC.lean:2320 *)
Theorem CL_Expr_allLevelParamsDefinedP_cut:
  !(params:CL_Name list) (e:CL_Expr). ~CL_Expr_hasLP e ==> CL_Expr_allLevelParamsDefinedP params e
Proof
  rw [Once CL_Expr_allLevelParamsDefinedP_def]
QED
