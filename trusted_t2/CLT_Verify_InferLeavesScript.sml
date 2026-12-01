Theory CLT_Verify_InferLeaves
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Expr CLT_Kernel_ExprOps
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.LeavesBounded  ConLeche/Verify/InferLeaves.lean:83-85 *)
Definition CL_Expr_LeavesBounded_def:
  CL_Expr_LeavesBounded e <=> !l. MEM l (CL_Expr_fvarLeaves e) ==> CL_Expr_looseBVarsBounded 0 (SND l)
End
