Theory CLT_SetTheory_Derive_TypeU
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetTheory_Core CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Sep CLT_SetTheory_Derive_Tg
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.Strict  ConLeche/SetTheory/Derive/TypeU.lean:57-58 *)
Definition CL_SetTheory_Strict_def:
  CL_SetTheory_Strict L X <=> X <> CL_SetTheory_pt L /\ ~L.Mem (CL_SetTheory_pt L) X
End

(* Lean: ConLeche.SetTheory.IsTy  ConLeche/SetTheory/Derive/TypeU.lean:60-61 *)
Definition CL_SetTheory_IsTy_def:
  CL_SetTheory_IsTy L X <=> L.Mem X (CL_SetTheory_univZero L) \/ CL_SetTheory_Strict L X
End

(* Lean: ConLeche.SetTheory.strictU  ConLeche/SetTheory/Derive/TypeU.lean:72-75 *)
Definition CL_SetTheory_strictU_def:
  CL_SetTheory_strictU L n =
    if n = 0 then CL_SetTheory_tg L 0 else CL_SetTheory_sep L (CL_SetTheory_tg L n) (CL_SetTheory_Strict L)
End

(* Lean: ConLeche.SetTheory.tyU  ConLeche/SetTheory/Derive/TypeU.lean:196-198 *)
Definition CL_SetTheory_tyU_def:
  CL_SetTheory_tyU L n =
    if n = 0 then CL_SetTheory_tg L 0 else CL_SetTheory_sep L (CL_SetTheory_tg L n) (CL_SetTheory_IsTy L)
End
