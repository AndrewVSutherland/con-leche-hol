Theory CLT_SetTheory_Derive_Sep
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetTheory_Core CLT_SetTheory_Derive_Empty
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.sep  ConLeche/SetTheory/Derive/Sep.lean:25-29 *)
Definition CL_SetTheory_sep_def:
  CL_SetTheory_sep L a p =
    if ?x. L.Mem x a /\ p x then
      L.image (\x. if p x then x else @x1. L.Mem x1 a /\ p x1) a
    else
      CL_SetTheory_empty L
End
