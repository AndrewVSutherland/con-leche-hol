Theory CL3_Semantics_Tower_SumTower_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Core CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.SumFieldsOkB  Semantics_Tower_SumTower.lean:574 *)
Definition CL_Semantics_SumFieldsOkB_def:
  (CL_Semantics_SumFieldsOkB : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> CL_Term_Term list list -> bool)
    (L:'V CL_SetTheory_ops)
    (w:num)
    (rho:num -> 'V)
    (Fss:CL_Term_Term list list) <=>
    !(Fs:CL_Term_Term list). MEM Fs Fss ==> CL_Semantics_FieldsOkB L w rho Fs
End

(* Lean: ConLeche.Semantics.SumFieldsOkB.bound  Semantics_Tower_SumTower.lean:579 *)
Theorem CL_Semantics_SumFieldsOkB_bound:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (rho:num -> 'V) (Fss:CL_Term_Term list list).
       CL_Semantics_SumFieldsOkB L w rho Fss ==>
       (!(Fs:CL_Term_Term list). MEM Fs Fss ==> w <> 0 ==> CL_Semantics_FieldsBound L w rho Fs))
Proof
  rw [CL_Semantics_SumFieldsOkB_def] >>
  metis_tac [CL_Semantics_FieldsOkB_toBound]
QED
