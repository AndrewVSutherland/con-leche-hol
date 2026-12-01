Theory FragT_EnvModel
Ancestors list arithmetic FragT_Interp

(* Lean: Fragment.TeleFit  whitepaper/Fragment/EnvModel.lean:62-70 *)
Definition TeleFit_def:
  TeleFit (L : 'V lib) (M : Name -> num list -> 'V) (phi : Name -> num) (rho : num -> 'V) _ [] = T /\
  TeleFit L M phi rho (Expr_pi A B) (a :: as) =
    (L.Mem (interp L M phi rho a) (interp L M phi rho A) /\
     TeleFit L M phi rho (Expr_inst B a 0) as) /\
  TeleFit L M phi rho _ (_ :: _) = F
End

(* Lean: Fragment.appList  whitepaper/Fragment/EnvModel.lean:72-73 *)
Definition appList_def:
  appList (L : 'V lib) (f : 'V) (vs : 'V list) = FOLDL L.app f vs
End

(* Lean: Fragment.TeleFitV  whitepaper/Fragment/EnvModel.lean:82-89 *)
Definition TeleFitV_def:
  TeleFitV (L : 'V lib) (M : Name -> num list -> 'V) (phi : Name -> num) _ _ [] = T /\
  TeleFitV L M phi rho (Expr_pi A B) (v :: vs) =
    (L.Mem v (interp L M phi rho A) /\ TeleFitV L M phi (cons v rho) B vs) /\
  TeleFitV L M phi _ _ (_ :: _) = F
End

(* Lean: Fragment.piBodyV  whitepaper/Fragment/EnvModel.lean:100-106 *)
Definition piBodyV_def:
  piBodyV (rho : num -> 'V) TT [] = SOME (TT, rho) /\
  piBodyV rho (Expr_pi _ B) (v :: vs) = piBodyV (cons v rho) B vs /\
  piBodyV _ _ (_ :: _) = NONE
End
