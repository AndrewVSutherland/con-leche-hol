Theory CLT3_Kernel_Inductives_FieldTele
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Expr
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.piBinders  ConLeche/Kernel/Inductives/FieldTele.lean:44-51 *)
Definition CL_Expr_piBinders_def:
  CL_Expr_piBinders (CL_Expr_forallE ty b) = (let (bs, e) = CL_Expr_piBinders b in (ty :: bs, e)) /\
  CL_Expr_piBinders e = ([], e)
End
