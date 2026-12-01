Theory CLT_SetTheory_Derive_Empty
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetTheory_Core
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.empty  ConLeche/SetTheory/Derive/Empty.lean:30-31 *)
Definition CL_SetTheory_empty_def:
  CL_SetTheory_empty L = @x. !z. ~L.Mem z x
End
