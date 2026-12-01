Theory CLT_SetModel_Ops
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_TypeU
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetModel.lamR  ConLeche/SetModel/Ops.lean:44-47 *)
Definition CL_SetModel_lamR_def:
  CL_SetModel_lamR L v A FF = if v = 0 then CL_SetTheory_pt L else CL_SetTheory_graph L FF A
End

(* Lean: ConLeche.SetModel.ptN  ConLeche/SetModel/Ops.lean:255-258 *)
Definition CL_SetModel_ptN_def:
  CL_SetModel_ptN L A FF = if !x. L.Mem x A ==> FF x = CL_SetTheory_pt L then 0 else 1
End

(* Lean: ConLeche.SetModel.lamV  ConLeche/SetModel/Ops.lean:263-264 *)
Definition CL_SetModel_lamV_def:
  CL_SetModel_lamV L A FF = CL_SetModel_lamR L (CL_SetModel_ptN L A FF) A FF
End

(* Lean: ConLeche.SetModel.propN  ConLeche/SetModel/Ops.lean:249-252 *)
Definition CL_SetModel_propN_def:
  CL_SetModel_propN L A B = if !x. L.Mem x A ==> L.Mem (B x) (CL_SetTheory_univZero L) then 0 else 1
End

(* Lean: ConLeche.SetModel.piR  ConLeche/SetModel/Ops.lean:39-42 *)
Definition CL_SetModel_piR_def:
  CL_SetModel_piR L v A B =
    if v = 0 then
      CL_SetTheory_truthVal L (!x. L.Mem x A ==> (?y. L.Mem y (B x)))
    else
      CL_SetTheory_piSet L A B
End

(* Lean: ConLeche.SetModel.piV  ConLeche/SetModel/Ops.lean:260-261 *)
Definition CL_SetModel_piV_def:
  CL_SetModel_piV L A B = CL_SetModel_piR L (CL_SetModel_propN L A B) A B
End

(* Lean: ConLeche.SetModel.AppliesTo  ConLeche/SetModel/Ops.lean:200-203 *)
Definition CL_SetModel_AppliesTo_def:
  CL_SetModel_AppliesTo L f a <=>
    f = CL_SetTheory_pt L \/ (?FF A. f = CL_SetTheory_graph L FF A /\ CL_SetTheory_IsTy L A /\ L.Mem a A)
End
