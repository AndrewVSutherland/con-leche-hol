Theory CLT_Verify_Shift
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.fvarsBelow  ConLeche/Verify/Shift.lean:27-36 *)
Definition CL_Expr_fvarsBelow_def:
  (CL_Expr_fvarsBelow d (CL_Expr_bvar _) <=> T) /\
  (CL_Expr_fvarsBelow d (CL_Expr_sort _) <=> T) /\
  (CL_Expr_fvarsBelow d (CL_Expr_const _ _) <=> T) /\
  (CL_Expr_fvarsBelow d (CL_Expr_lit _) <=> T) /\
  (CL_Expr_fvarsBelow d (CL_Expr_fvar idx _) <=> idx < d) /\
  (CL_Expr_fvarsBelow d (CL_Expr_app f a) <=> CL_Expr_fvarsBelow d f /\ CL_Expr_fvarsBelow d a) /\
  (CL_Expr_fvarsBelow d (CL_Expr_lam ty body) <=> CL_Expr_fvarsBelow d ty /\ CL_Expr_fvarsBelow d body) /\
  (CL_Expr_fvarsBelow d (CL_Expr_forallE ty body) <=> CL_Expr_fvarsBelow d ty /\ CL_Expr_fvarsBelow d body) /\
  (CL_Expr_fvarsBelow d (CL_Expr_letE ty vall body) <=>
     CL_Expr_fvarsBelow d ty /\ CL_Expr_fvarsBelow d vall /\ CL_Expr_fvarsBelow d body) /\
  (CL_Expr_fvarsBelow d (CL_Expr_proj _ _ e) <=> CL_Expr_fvarsBelow d e)
End

(* Lean: ConLeche.Expr.WScoped  ConLeche/Verify/Shift.lean:78-91 *)
Definition CL_Expr_WScoped_def:
  (CL_Expr_WScoped d (CL_Expr_fvar idx ty) <=> idx < d /\ CL_Expr_WScoped idx ty) /\
  (CL_Expr_WScoped d (CL_Expr_app f a) <=> CL_Expr_WScoped d f /\ CL_Expr_WScoped d a) /\
  (CL_Expr_WScoped d (CL_Expr_lam ty body) <=> CL_Expr_WScoped d ty /\ CL_Expr_WScoped d body) /\
  (CL_Expr_WScoped d (CL_Expr_forallE ty body) <=> CL_Expr_WScoped d ty /\ CL_Expr_WScoped d body) /\
  (CL_Expr_WScoped d (CL_Expr_letE ty vall body) <=>
     CL_Expr_WScoped d ty /\ CL_Expr_WScoped d vall /\ CL_Expr_WScoped d body) /\
  (CL_Expr_WScoped d (CL_Expr_proj _ _ e) <=> CL_Expr_WScoped d e) /\
  (CL_Expr_WScoped _ (CL_Expr_bvar _) <=> T) /\
  (CL_Expr_WScoped _ (CL_Expr_sort _) <=> T) /\
  (CL_Expr_WScoped _ (CL_Expr_const _ _) <=> T) /\
  (CL_Expr_WScoped _ (CL_Expr_lit _) <=> T)
End
