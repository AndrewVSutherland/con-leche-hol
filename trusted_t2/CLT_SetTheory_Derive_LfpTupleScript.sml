Theory CLT_SetTheory_Derive_LfpTuple
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_Sep CLT_SetTheory_Derive_TypeU
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.TupleLe  ConLeche/SetTheory/Derive/LfpTuple.lean:55-57 *)
Definition CL_SetTheory_TupleLe_def:
  CL_SetTheory_TupleLe L k Is X Y <=> !m. m < k ==> CL_SetTheory_FamLe L (Is m) (X m) (Y m)
End

(* Lean: ConLeche.SetTheory.InTupleSpace  ConLeche/SetTheory/Derive/LfpTuple.lean:39-42 *)
Definition CL_SetTheory_InTupleSpace_def:
  CL_SetTheory_InTupleSpace L w k Is X <=> !m. m < k ==> L.Mem (X m) (CL_SetTheory_famSpace L w (Is m))
End

(* Lean: ConLeche.SetTheory.IsClosedTuple  ConLeche/SetTheory/Derive/LfpTuple.lean:62-64 *)
Definition CL_SetTheory_IsClosedTuple_def:
  CL_SetTheory_IsClosedTuple L w k Is Phi X <=>
    CL_SetTheory_InTupleSpace L w k Is X /\ CL_SetTheory_TupleLe L k Is (Phi X) X
End

(* Lean: ConLeche.SetTheory.lfpTuple  ConLeche/SetTheory/Derive/LfpTuple.lean:78-87 *)
Definition CL_SetTheory_lfpTuple_def:
  CL_SetTheory_lfpTuple L w k Is Phi m =
    if ?L1. CL_SetTheory_IsClosedTuple L w k Is Phi L1 then
      CL_SetTheory_famOf L
        (\i.
           CL_SetTheory_dropTo L (CL_SetTheory_strictU L w)
             (CL_SetTheory_sep L (CL_SetTheory_app L ((@x. CL_SetTheory_IsClosedTuple L w k Is Phi x) m) i)
                (\x. !X. CL_SetTheory_IsClosedTuple L w k Is Phi X ==> L.Mem x (CL_SetTheory_app L (X m) i))))
        (Is m)
    else
      CL_SetTheory_famOf L (\x. CL_SetTheory_empty L) (Is m)
End
