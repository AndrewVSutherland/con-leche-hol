Theory CLT_SetTheory_Derive_Natrec
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Omega
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.natIter  ConLeche/SetTheory/Derive/Natrec.lean:25-28 *)
Definition CL_SetTheory_natIter_def:
  CL_SetTheory_natIter L z s 0 = z /\
  CL_SetTheory_natIter L z s (SUC k) =
    CL_SetTheory_app L (CL_SetTheory_app L s (CL_SetTheory_vnat L k)) (CL_SetTheory_natIter L z s k)
End

(* Lean: ConLeche.SetTheory.natrec  ConLeche/SetTheory/Derive/Natrec.lean:31-34 *)
Definition CL_SetTheory_natrec_def:
  CL_SetTheory_natrec L z s n =
    if ?k. n = CL_SetTheory_vnat L k then
      CL_SetTheory_natIter L z s (@x. n = CL_SetTheory_vnat L x)
    else
      CL_SetTheory_empty L
End
