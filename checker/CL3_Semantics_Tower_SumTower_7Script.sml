Theory CL3_Semantics_Tower_SumTower_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TupleTower_1
  CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5
  CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.towers_facts  Semantics_Tower_SumTower.lean:595 *)
Theorem CL_Semantics_towers_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (rho:num -> 'V) (Fss:CL_Term_Term list list).
       CL_Semantics_SumFieldsOkB L w rho Fss ==>
       (!(TT:CL_Term_Term).
          MEM TT (MAP (CL_Semantics_towerBodyAV w) Fss) ==>
          L.Mem (CL_Semantics_interp L rho TT) (CL_SetTheory_univ L w)) /\
       (!(TT:CL_Term_Term).
          MEM TT (MAP (CL_Semantics_towerBodyAV w) Fss) ==> CL_Semantics_WellDenoted L rho TT))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  conj_tac >> rw [MEM_MAP] >-
    (`w <> 0 ==> CL_Semantics_FieldsBound L w rho y` by
       metis_tac [CL_Semantics_SumFieldsOkB_bound] >>
     metis_tac [CL_Semantics_towerBodyAV_interp, CL_Semantics_towerSet_univ_of_okB]) >>
  metis_tac [CL_Semantics_SumFieldsOkB_def, CL_Semantics_towerBodyAV_wellDenoted]
QED
