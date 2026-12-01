Theory CLT_SetTheory_Basic
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Omega
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.natzero  ConLeche/SetTheory/Basic.lean:61-62 *)
Definition CL_SetTheory_natzero_def:
  CL_SetTheory_natzero L = CL_SetTheory_empty L
End

(* Lean: ConLeche.SetTheory.natsucc  ConLeche/SetTheory/Basic.lean:64-65 *)
Definition CL_SetTheory_natsucc_def:
  CL_SetTheory_natsucc L = CL_SetTheory_vsucc L
End
