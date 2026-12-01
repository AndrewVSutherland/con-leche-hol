Theory CLT_SetTheory_Derive_Pt
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Pair
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.ptTag  ConLeche/SetTheory/Derive/Pt.lean:44-46 *)
Definition CL_SetTheory_ptTag_def:
  CL_SetTheory_ptTag L =
    L.upair (CL_SetTheory_empty L) (CL_SetTheory_sing L (CL_SetTheory_sing L (CL_SetTheory_empty L)))
End

(* Lean: ConLeche.SetTheory.pt  ConLeche/SetTheory/Derive/Pt.lean:68-69 *)
Definition CL_SetTheory_pt_def:
  CL_SetTheory_pt L = CL_SetTheory_sing L (CL_SetTheory_ptTag L)
End

(* Lean: ConLeche.SetTheory.unitSet  ConLeche/SetTheory/Derive/Pt.lean:98-99 *)
Definition CL_SetTheory_unitSet_def:
  CL_SetTheory_unitSet L = CL_SetTheory_sing L (CL_SetTheory_pt L)
End

(* Lean: ConLeche.SetTheory.univZero  ConLeche/SetTheory/Derive/Pt.lean:108-110 *)
Definition CL_SetTheory_univZero_def:
  CL_SetTheory_univZero L = L.power (CL_SetTheory_unitSet L)
End

(* Lean: ConLeche.SetTheory.truthVal  ConLeche/SetTheory/Derive/Pt.lean:141-143 *)
Definition CL_SetTheory_truthVal_def:
  CL_SetTheory_truthVal L p = if p then CL_SetTheory_unitSet L else CL_SetTheory_empty L
End

(* Lean: ConLeche.SetTheory.eqv  ConLeche/SetTheory/Derive/Pt.lean:183-184 *)
Definition CL_SetTheory_eqv_def:
  CL_SetTheory_eqv (L:'V CL_SetTheory_ops) (x:'V) (y:'V) = CL_SetTheory_truthVal L (x = y)
End
