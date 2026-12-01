Theory CL3_Semantics_Tower_FixTower_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CLT_SetTheory_Derive_Pt CLT_SetModel_TupleTower CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4
  CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8
  CL3_SetModel_TupleTower_9 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.idxTyAV_facts  Semantics_Tower_FixTower.lean:49 *)
Theorem CL_Semantics_idxTyAV_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (rhop:num -> 'V) (Ids:CL_Term_Term list).
       CL_Semantics_IdxOk L u rhop Ids ==>
       CL_Semantics_interp L rhop (CL_Semantics_idxTyAV u Ids) = CL_Semantics_idxSet L u rhop Ids /\
       L.Mem (CL_Semantics_idxSet L u rhop Ids) (CL_SetTheory_univ L u) /\
       CL_Semantics_WellDenoted L rhop (CL_Semantics_idxTyAV u Ids))
Proof
  rpt strip_tac >>
  fs [CL_Semantics_IdxOk_def, CL_Semantics_idxTyAV_def,
      CL_Semantics_idxSet_def] >>
  metis_tac [CL_Semantics_towerBodyAV_interp,
             CL_Semantics_towerSet_univ_of_okB,
             CL_Semantics_towerBodyAV_wellDenoted]
QED

Theorem teleOfFields_length[local]:
  !Ids rhop. CL_TeleS_ok (LENGTH Ids) (CL_Semantics_teleOfFields L rhop Ids)
Proof
  Induct >> simp [CL_Semantics_teleOfFields_def, CL_TeleS_ok_nil,
                  CL_TeleS_ok_cons]
QED

(* Lean: ConLeche.Semantics.tupW_mem  Semantics_Tower_FixTower.lean:54 *)
Theorem CL_Semantics_tupW_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (rhop:num -> 'V) (Ids:CL_Term_Term list) (is:'V list).
       CL_Semantics_SpineFit L rhop Ids is ==>
       L.Mem (CL_Semantics_tupW L u is) (CL_Semantics_idxSet L u rhop Ids))
Proof
  rpt strip_tac >>
  `CL_SetTheory_Tower_FitsS L (LENGTH Ids)
      (CL_Semantics_teleOfFields L rhop Ids) is` by
    metis_tac [CL_Semantics_fitsS_teleOfFields] >>
  Cases_on `u = 0` >>
  gvs [CL_Semantics_tupW_def, CL_Semantics_idxSet_def] >>
  metis_tac [teleOfFields_length, CL_SetTheory_Tower_pt_mem_tower,
             CL_SetTheory_Tower_mkTower_mem]
QED
