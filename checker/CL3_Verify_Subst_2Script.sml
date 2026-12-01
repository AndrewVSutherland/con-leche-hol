Theory CL3_Verify_Subst_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT_Kernel_Expr CLT_Kernel_ExprOps
  CL_Verify_Subst_1 CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Verify_Subst_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.ErasedEq.trans  Verify_Subst.lean:315 *)
Theorem CL_Expr_ErasedEq_trans:
  !(e1:CL_Expr) (e2:CL_Expr) (e3:CL_Expr).
    CL_Expr_ErasedEq e1 e2 ==> CL_Expr_ErasedEq e2 e3 ==> CL_Expr_ErasedEq e1 e3
Proof
  Induct_on `e1` >> rpt gen_tac >>
  Cases_on `e2` >> simp [CL_Expr_ErasedEq_def] >>
  Cases_on `e3` >> simp [CL_Expr_ErasedEq_def] >>
  metis_tac []
QED
