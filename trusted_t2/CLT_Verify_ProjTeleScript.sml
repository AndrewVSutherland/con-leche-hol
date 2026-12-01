Theory CLT_Verify_ProjTele
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Expr
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.projTele  ConLeche/Verify/ProjTele.lean:32-36 *)
Definition CL_projTele_def:
  CL_projTele 0 body = body /\
  CL_projTele (SUC k) body = CL_Expr_forallE (CL_Expr_sort CL_Level_zero) (CL_projTele k body)
End
