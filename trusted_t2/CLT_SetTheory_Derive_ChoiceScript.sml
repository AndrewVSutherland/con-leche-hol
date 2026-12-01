Theory CLT_SetTheory_Derive_Choice
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetTheory_Core
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.schoice  ConLeche/SetTheory/Derive/Choice.lean:26-29 *)
Definition CL_SetTheory_schoice_def:
  CL_SetTheory_schoice L A = if ?x. L.Mem x A then @x. L.Mem x A else A
End
