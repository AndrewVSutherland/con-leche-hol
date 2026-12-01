Theory CL3_Semantics_Tower_FixTower_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Core CLT_SetModel_TupleTower CL3_SetModel_TupleTower_1
  CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5
  CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem fixTower9_teleOfFields_ok[local]:
  !Ids rhop. CL_TeleS_ok (LENGTH Ids) (CL_Semantics_teleOfFields L rhop Ids)
Proof
  Induct >> simp [CL_Semantics_teleOfFields_def, CL_TeleS_ok_nil, CL_TeleS_ok_cons]
QED

(* Lean: ConLeche.Semantics.mem_idxSet_elim  Semantics_Tower_FixTower.lean:427 *)
Theorem CL_Semantics_mem_idxSet_elim:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (rhop:num -> 'V) (Ids:CL_Term_Term list) (t:'V).
       L.Mem t (CL_Semantics_idxSet L u rhop Ids) ==>
       (?(is:'V list). CL_Semantics_SpineFit L rhop Ids is /\ t = CL_Semantics_tupW L u is))
Proof
  rw [CL_Semantics_idxSet_def] >> Cases_on `u = 0`
  >- (gvs [] >>
      `t = CL_SetTheory_pt L /\
       ?ass. CL_SetTheory_Tower_FitsS L (LENGTH Ids)
               (CL_Semantics_teleOfFields L rhop Ids) ass` by
        metis_tac [CL_SetTheory_Tower_towerSet_zero_elim, fixTower9_teleOfFields_ok] >>
      qexists_tac `ass` >>
      metis_tac [CL_Semantics_fitsS_teleOfFields, CL_Semantics_tupW_zero]) >>
  drule_all CL_Semantics_towerSet_elim_teleOfFields >> strip_tac >>
  qexists_tac `CL_SetTheory_Tower_projList L (LENGTH Ids) t` >>
  metis_tac [CL_Semantics_tupW_pos]
QED
