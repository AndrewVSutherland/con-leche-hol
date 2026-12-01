Theory CLT_SetTheory_Derive_Univ
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetTheory_Core CLT_SetTheory_Derive_TypeU
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.univ  ConLeche/SetTheory/Derive/Univ.lean:34-35 *)
Definition CL_SetTheory_univ_def:
  CL_SetTheory_univ L = CL_SetTheory_tyU L
End
