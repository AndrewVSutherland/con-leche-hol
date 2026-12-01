Theory CL3_Semantics_Tower_SumTower_15
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Core CLT_SetModel_TupleTower CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3
  CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7
  CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.restricted_member_intro  Semantics_Tower_SumTower.lean:1028 *)
Theorem CL_Semantics_restricted_member_intro:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Fs:CL_Term_Term list) (eqs:(CL_Term_Term # CL_Term_Term) list) (rho:num -> 'V) (bs:'V list).
       CL_Semantics_SpineFit L rho Fs bs ==>
       CL_Semantics_EqAll L (CL_Semantics_consList bs rho) eqs ==>
       L.Mem (if w = 0 then CL_SetTheory_pt L else CL_SetTheory_Tower_mkTower L (bs ++ [CL_SetTheory_pt L]))
         (CL_SetTheory_Tower_towerSet L w (LENGTH (Fs ++ [CL_Semantics_idxEqAV eqs]))
            (CL_Semantics_teleOfFields L rho (Fs ++ [CL_Semantics_idxEqAV eqs]))))
Proof
  rpt strip_tac >>
  `CL_Semantics_SpineFit L rho (Fs ++ [CL_Semantics_idxEqAV eqs])
     (bs ++ [CL_SetTheory_pt L])` by
    (drule CL_Semantics_spineFit_append_idxEq >>
     disch_then (fn th => simp [th]) >> qexists_tac `bs` >> simp []) >>
  Cases_on `w = 0` >> asm_rewrite_tac [] >-
    metis_tac [CL_Semantics_pt_mem_tower_teleOfFields] >>
  metis_tac [CL_Semantics_mkTower_mem_teleOfFields]
QED
