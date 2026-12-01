Theory CLT_SetTheory_Derive_Omega
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Sep
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.vsucc  ConLeche/SetTheory/Derive/Omega.lean:36-37 *)
Definition CL_SetTheory_vsucc_def:
  CL_SetTheory_vsucc L n = CL_SetTheory_binUnion L n (CL_SetTheory_sing L n)
End

(* Lean: ConLeche.SetTheory.Inductive  ConLeche/SetTheory/Derive/Omega.lean:47-49 *)
Definition CL_SetTheory_Inductive_def:
  CL_SetTheory_Inductive L II <=>
    L.Mem (CL_SetTheory_empty L) II /\ (!n. L.Mem n II ==> L.Mem (CL_SetTheory_vsucc L n) II)
End

(* Lean: ConLeche.SetTheory.vnat  ConLeche/SetTheory/Derive/Omega.lean:83-86 *)
Definition CL_SetTheory_vnat_def:
  CL_SetTheory_vnat L 0 = CL_SetTheory_empty L /\
  CL_SetTheory_vnat L (SUC k) = CL_SetTheory_vsucc L (CL_SetTheory_vnat L k)
End

(* Lean: ConLeche.SetTheory.omega  ConLeche/SetTheory/Derive/Omega.lean:60-63 *)
Definition CL_SetTheory_omega_def:
  CL_SetTheory_omega L =
    CL_SetTheory_sep L (L.univChain 1) (\n. !II. CL_SetTheory_Inductive L II ==> L.Mem n II)
End
