Theory CLT_SetTheory_Derive_LfpFam
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Sep CLT_SetTheory_Derive_TypeU
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.dropTo  ConLeche/SetTheory/Derive/LfpFam.lean:82-83 *)
Definition CL_SetTheory_dropTo_def:
  CL_SetTheory_dropTo L CC SS = if L.Mem SS CC then SS else CL_SetTheory_empty L
End

(* Lean: ConLeche.SetTheory.famOf  ConLeche/SetTheory/Derive/LfpFam.lean:127-131 *)
Definition CL_SetTheory_famOf_def:
  CL_SetTheory_famOf L G II = if ?i. L.Mem i II then CL_SetTheory_graph L G II else CL_SetTheory_pt L
End

(* Lean: ConLeche.SetTheory.FamLe  ConLeche/SetTheory/Derive/LfpFam.lean:59-60 *)
Definition CL_SetTheory_FamLe_def:
  CL_SetTheory_FamLe L II X Y <=>
    !i. L.Mem i II ==> CL_SetTheory_Subset L (CL_SetTheory_app L X i) (CL_SetTheory_app L Y i)
End

(* Lean: ConLeche.SetTheory.famSpaceIn  ConLeche/SetTheory/Derive/LfpFam.lean:117-124 *)
Definition CL_SetTheory_famSpaceIn_def:
  CL_SetTheory_famSpaceIn L CC II =
    if ?i. L.Mem i II then CL_SetTheory_piSet L II (\x. CC) else CL_SetTheory_unitSet L
End

(* Lean: ConLeche.SetTheory.IsClosedFamIn  ConLeche/SetTheory/Derive/LfpFam.lean:156-159 *)
Definition CL_SetTheory_IsClosedFamIn_def:
  CL_SetTheory_IsClosedFamIn L CC II FF X <=>
    L.Mem X (CL_SetTheory_famSpaceIn L CC II) /\ CL_SetTheory_FamLe L II (CL_SetTheory_app L FF X) X
End

(* Lean: ConLeche.SetTheory.lfpFamIn  ConLeche/SetTheory/Derive/LfpFam.lean:205-213 *)
Definition CL_SetTheory_lfpFamIn_def:
  CL_SetTheory_lfpFamIn L CC II FF =
    if ?L1. CL_SetTheory_IsClosedFamIn L CC II FF L1 then
      CL_SetTheory_famOf L
        (\i.
           CL_SetTheory_dropTo L CC
             (CL_SetTheory_sep L (CL_SetTheory_app L (@x. CL_SetTheory_IsClosedFamIn L CC II FF x) i)
                (\x. !X. CL_SetTheory_IsClosedFamIn L CC II FF X ==> L.Mem x (CL_SetTheory_app L X i))))
        II
    else
      CL_SetTheory_famOf L (\x. CL_SetTheory_empty L) II
End

(* Lean: ConLeche.SetTheory.famSpace  ConLeche/SetTheory/Derive/LfpFam.lean:333-335 *)
Definition CL_SetTheory_famSpace_def:
  CL_SetTheory_famSpace L w II = CL_SetTheory_famSpaceIn L (CL_SetTheory_strictU L w) II
End

(* Lean: ConLeche.SetTheory.lfpFamSet  ConLeche/SetTheory/Derive/LfpFam.lean:361-362 *)
Definition CL_SetTheory_lfpFamSet_def:
  CL_SetTheory_lfpFamSet L w II FF = CL_SetTheory_lfpFamIn L (CL_SetTheory_strictU L w) II FF
End
