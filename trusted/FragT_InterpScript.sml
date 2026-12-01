Theory FragT_Interp
Ancestors list arithmetic FragT_Lib FragT_Env

(* Lean: Fragment.cons  whitepaper/Fragment/Interp.lean:69-72 *)
Definition cons_def:
  cons (x : 'V) (rho : num -> 'V) 0 = x /\
  cons x rho (SUC i) = rho i
End

(* Lean: Fragment.interp  whitepaper/Fragment/Interp.lean:138-146 *)
Definition interp_def:
  interp (L : 'V lib) (M : Name -> num list -> 'V) (phi : Name -> num) rho (Expr_bvar i) = rho i /\
  interp L M phi _ (Expr_sort u) = SetLib_typeU L (Level_eval phi u) /\
  interp L M phi _ (Expr_const c ls) = M c (MAP (Level_eval phi) ls) /\
  interp L M phi rho (Expr_app f a) = L.app (interp L M phi rho f) (interp L M phi rho a) /\
  interp L M phi rho (Expr_lam A b) =
    SetLib_lamV L (interp L M phi rho A) (\x. interp L M phi (cons x rho) b) /\
  interp L M phi rho (Expr_pi A B) =
    SetLib_piV L (interp L M phi rho A) (\x. interp L M phi (cons x rho) B) /\
  interp L M phi rho (Expr_letE _ v b) = interp L M phi (cons (interp L M phi rho v) rho) b
End
