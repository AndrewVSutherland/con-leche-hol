Theory CLT_SetTheory_Derive_Pair
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetTheory_Core
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.sing  ConLeche/SetTheory/Derive/Pair.lean:25-26 *)
Definition CL_SetTheory_sing_def:
  CL_SetTheory_sing L a = L.upair a a
End

(* Lean: ConLeche.SetTheory.binUnion  ConLeche/SetTheory/Derive/Pair.lean:41-42 *)
Definition CL_SetTheory_binUnion_def:
  CL_SetTheory_binUnion L a b = L.sUnion (L.upair a b)
End

(* Lean: ConLeche.SetTheory.kpair  ConLeche/SetTheory/Derive/Pair.lean:55-56 *)
Definition CL_SetTheory_kpair_def:
  CL_SetTheory_kpair L a b = L.upair (CL_SetTheory_sing L a) (L.upair a b)
End
