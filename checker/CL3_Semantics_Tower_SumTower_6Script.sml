Theory CL3_Semantics_Tower_SumTower_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3
  CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7
  CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.selFibre_towers  Semantics_Tower_SumTower.lean:583 *)
Theorem CL_Semantics_selFibre_towers:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (rho:num -> 'V) (Fss:CL_Term_Term list list).
       (!(Fs:CL_Term_Term list). MEM Fs Fss ==> w <> 0 ==> CL_Semantics_FieldsBound L w rho Fs) ==>
       (!(i:num).
          CL_Semantics_selFibre L rho (MAP (CL_Semantics_towerBodyAV w) Fss) i =
            CL_Semantics_sumFibre L w rho Fss i))
Proof
  rw [CL_Semantics_selFibre_def, CL_Semantics_sumFibre_def,
      CL_List_getD_def, CL_Option_getD_def, oEL_THM] >>
  Cases_on `i < LENGTH Fss` >> simp [EL_MAP] >>
  irule CL_Semantics_towerBodyAV_interp >>
  metis_tac [EL_MEM]
QED
