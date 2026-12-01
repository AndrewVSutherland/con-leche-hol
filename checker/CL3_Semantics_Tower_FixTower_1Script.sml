Theory CL3_Semantics_Tower_FixTower_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Core CLT_SetModel_TupleTower
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.tupW  Semantics_Tower_FixTower.lean:29 *)
Definition CL_Semantics_tupW_def:
  (CL_Semantics_tupW : 'V CL_SetTheory_ops -> num -> 'V list -> 'V) (L:'V CL_SetTheory_ops) (u:num)
    (is:'V list) =
    if u = 0 then CL_SetTheory_pt L else CL_SetTheory_Tower_mkTower L is
End

(* Lean: ConLeche.Semantics.tupW_zero  Semantics_Tower_FixTower.lean:33 *)
Theorem CL_Semantics_tupW_zero:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> (!(is:'V list). CL_Semantics_tupW L 0 is = CL_SetTheory_pt L)
Proof
  simp [CL_Semantics_tupW_def]
QED

(* Lean: ConLeche.Semantics.tupW_pos  Semantics_Tower_FixTower.lean:34 *)
Theorem CL_Semantics_tupW_pos:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num). u <> 0 ==> (!(is:'V list). CL_Semantics_tupW L u is = CL_SetTheory_Tower_mkTower L is))
Proof
  simp [CL_Semantics_tupW_def]
QED
