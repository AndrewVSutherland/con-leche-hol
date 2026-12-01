Theory CL3_Verify_StrLitExpr_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CL_Verify_Shift_1 CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr CL_Verify_StrLitExpr_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.strLitToConstructor_shiftFrom  Verify_StrLitExpr.lean:95 *)
Theorem CL_strLitToConstructor_shiftFrom:
  !(s:CL_String) (p:num). CL_Expr_shiftFrom p (CL_strLitToConstructor s) = CL_strLitToConstructor s
Proof
  simp [CL_Expr_shiftFrom_eq_self_of_not_hasFvar, CL_strLitToConstructor_hasFvar]
QED
