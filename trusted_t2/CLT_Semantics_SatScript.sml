Theory CLT_Semantics_Sat
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Semantics_Interp CLT_SetTheory_Core CLT_Term_Syntax
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.Sat  ConLeche/Semantics/Sat.lean:26-30 *)
Definition CL_Semantics_Sat_def:
  CL_Semantics_Sat L Deltaa rho <=>
    !i Aa. oEL i Deltaa = SOME Aa ==> L.Mem (rho i) (CL_Semantics_interp L (\j. rho (j + i + 1)) Aa)
End
