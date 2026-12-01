Theory CLT_SetTheory_Derive_Sigma
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.sigmaSet  ConLeche/SetTheory/Derive/Sigma.lean:27-29 *)
Definition CL_SetTheory_sigmaSet_def:
  CL_SetTheory_sigmaSet L w A B =
    if w = 0 then
      CL_SetTheory_truthVal L (?x. L.Mem x A /\ (?y. L.Mem y (B x)))
    else
      CL_SetTheory_sigmaPairs L A B
End

(* Lean: ConLeche.SetTheory.spair  ConLeche/SetTheory/Derive/Sigma.lean:31-32 *)
Definition CL_SetTheory_spair_def:
  CL_SetTheory_spair L a b = CL_SetTheory_kpair L a b
End

(* Lean: ConLeche.SetTheory.sfst  ConLeche/SetTheory/Derive/Sigma.lean:35-37 *)
Definition CL_SetTheory_sfst_def:
  CL_SetTheory_sfst L p =
    if ?a b. p = CL_SetTheory_kpair L a b then @x. ?b. p = CL_SetTheory_kpair L x b else CL_SetTheory_pt L
End

(* Lean: ConLeche.SetTheory.ssnd  ConLeche/SetTheory/Derive/Sigma.lean:40-43 *)
Definition CL_SetTheory_ssnd_def:
  CL_SetTheory_ssnd L p =
    if ?a b. p = CL_SetTheory_kpair L a b then
      @x. p = CL_SetTheory_kpair L (@x1. ?b. p = CL_SetTheory_kpair L x1 b) x
    else
      CL_SetTheory_pt L
End

(* Lean: ConLeche.SetTheory.unitSetAt  ConLeche/SetTheory/Derive/Sigma.lean:159-160 *)
Definition CL_SetTheory_unitSetAt_def:
  CL_SetTheory_unitSetAt L w =
    if w = 0 then CL_SetTheory_unitSet L else CL_SetTheory_sing L (CL_SetTheory_empty L)
End

(* Lean: ConLeche.SetTheory.unitAt  ConLeche/SetTheory/Derive/Sigma.lean:163-164 *)
Definition CL_SetTheory_unitAt_def:
  CL_SetTheory_unitAt L w = if w = 0 then CL_SetTheory_pt L else CL_SetTheory_empty L
End
