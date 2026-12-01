Theory CLT_Semantics_WellDenoted
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Semantics_Interp CLT_SetModel_Ops CLT_SetTheory_Core CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Univ CLT_Term_Syntax
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.WellDenoted  ConLeche/Semantics/WellDenoted.lean:47-72 *)
Definition CL_Semantics_WellDenoted_def:
  (CL_Semantics_WellDenoted L rho (CL_Term_Term_pi A B) <=>
     CL_Semantics_WellDenoted L rho A /\
     CL_SetTheory_IsTy L (CL_Semantics_interp L rho A) /\
     (!x. L.Mem x (CL_Semantics_interp L rho A) ==> CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) B) /\
     (!x.
        L.Mem x (CL_Semantics_interp L rho A) ==>
        CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_cons x rho) B))) /\
  (CL_Semantics_WellDenoted L rho (CL_Term_Term_lam A b) <=>
     CL_Semantics_WellDenoted L rho A /\
     CL_SetTheory_IsTy L (CL_Semantics_interp L rho A) /\
     (!x. L.Mem x (CL_Semantics_interp L rho A) ==> CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) b)) /\
  (CL_Semantics_WellDenoted L rho (CL_Term_Term_app f a) <=>
     CL_Semantics_WellDenoted L rho f /\
     CL_Semantics_WellDenoted L rho a /\
     CL_SetModel_AppliesTo L (CL_Semantics_interp L rho f) (CL_Semantics_interp L rho a)) /\
  (CL_Semantics_WellDenoted L rho (CL_Term_Term_fst e) <=>
     CL_Semantics_WellDenoted L rho e /\
     (?u v A Bf.
        L.Mem (CL_Semantics_interp L rho e) (CL_SetTheory_sigmaSet L (MAX u v) A Bf) /\
        L.Mem A (CL_SetTheory_univ L u) /\
        (!x. L.Mem x A ==> L.Mem (Bf x) (CL_SetTheory_univ L v)))) /\
  (CL_Semantics_WellDenoted L rho (CL_Term_Term_snd e) <=>
     CL_Semantics_WellDenoted L rho e /\
     (?u v A Bf.
        L.Mem (CL_Semantics_interp L rho e) (CL_SetTheory_sigmaSet L (MAX u v) A Bf) /\
        L.Mem A (CL_SetTheory_univ L u) /\
        (!x. L.Mem x A ==> L.Mem (Bf x) (CL_SetTheory_univ L v)))) /\
  (CL_Semantics_WellDenoted L rho (CL_Term_Term_eqE a b) <=>
     CL_Semantics_WellDenoted L rho a /\ CL_Semantics_WellDenoted L rho b) /\
  (CL_Semantics_WellDenoted L rho (CL_Term_Term_letE v b) <=>
     CL_Semantics_WellDenoted L rho v /\
     CL_Semantics_WellDenoted L (CL_Semantics_cons (CL_Semantics_interp L rho v) rho) b) /\
  (CL_Semantics_WellDenoted L _ (CL_Term_Term_bvar _) <=> T) /\
  (CL_Semantics_WellDenoted L _ (CL_Term_Term_sort _) <=> T) /\
  (CL_Semantics_WellDenoted L _ (CL_Term_Term_const _ _) <=> T) /\
  (CL_Semantics_WellDenoted L _ CL_Term_Term_prf <=> T)
End
