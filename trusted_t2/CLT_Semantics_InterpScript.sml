Theory CLT_Semantics_Interp
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetModel_Ops CLT_SetModel_Value CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Univ CLT_Term_Syntax
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.cons  ConLeche/Semantics/Interp.lean:61-64 *)
Definition CL_Semantics_cons_def:
  CL_Semantics_cons x rho 0 = x /\
  CL_Semantics_cons x rho (SUC i) = rho i
End

(* Lean: ConLeche.Semantics.interp  ConLeche/Semantics/Interp.lean:132-145 *)
Definition CL_Semantics_interp_def:
  CL_Semantics_interp L rho (CL_Term_Term_bvar i) = rho i /\
  CL_Semantics_interp L _ (CL_Term_Term_sort u) = CL_SetTheory_univ L u /\
  CL_Semantics_interp L _ (CL_Term_Term_const c us) = CL_SetModel_bval L c us /\
  CL_Semantics_interp L rho (CL_Term_Term_app f a) =
    CL_SetTheory_app L (CL_Semantics_interp L rho f) (CL_Semantics_interp L rho a) /\
  CL_Semantics_interp L rho (CL_Term_Term_lam A b) =
    CL_SetModel_lamV L (CL_Semantics_interp L rho A) (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) b) /\
  CL_Semantics_interp L rho (CL_Term_Term_pi A B) =
    CL_SetModel_piV L (CL_Semantics_interp L rho A) (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) B) /\
  CL_Semantics_interp L rho (CL_Term_Term_letE v b) =
    CL_Semantics_interp L (CL_Semantics_cons (CL_Semantics_interp L rho v) rho) b /\
  CL_Semantics_interp L rho (CL_Term_Term_eqE a b) =
    CL_SetTheory_eqv L (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho b) /\
  CL_Semantics_interp L rho (CL_Term_Term_fst e) = CL_SetTheory_sfst L (CL_Semantics_interp L rho e) /\
  CL_Semantics_interp L rho (CL_Term_Term_snd e) = CL_SetTheory_ssnd L (CL_Semantics_interp L rho e) /\
  CL_Semantics_interp L _ CL_Term_Term_prf = CL_SetTheory_pt L
End
