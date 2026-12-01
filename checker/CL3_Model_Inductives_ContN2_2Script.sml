Theory CL3_Model_Inductives_ContN2_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Graphs CLT_Semantics_Interp CLT_SetTheory_Derive_Sigma
  CLT_SetTheory_Core CL_SetTheory_Derive_Pt_2 CLT_SetTheory_Derive_Pair CL_SetTheory_Derive_Graphs_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetTheory_Derive_Sigma_1
  CL3_SetTheory_Derive_Sigma_2 CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3
  CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7
  CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Model_Inductives_ContN2_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.not_mem_idxSet_of_noFit  Model_Inductives_ContN2.lean:226 *)
Theorem CL_Model_not_mem_idxSet_of_noFit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (rho:num -> 'V) (Fs:CL_Term_Term list).
       (!(vs:'V list). ~CL_Semantics_SpineFit L rho Fs vs) ==>
       (!(z:'V). ~L.Mem z (CL_Semantics_idxSet L u rho Fs)))
Proof
  gen_tac >> strip_tac >> Induct_on `Fs`
  >- (rpt gen_tac >> disch_then (qspec_then `[]` mp_tac) >>
      simp [CL_Semantics_SpineFit_def]) >>
  rpt gen_tac >> disch_tac >>
  `!x. L.Mem x (CL_Semantics_interp L rho h) ==>
       !y. ~L.Mem y (CL_Semantics_idxSet L u (CL_Semantics_cons x rho) Fs)` by
    (gen_tac >> disch_tac >> first_x_assum irule >>
     gen_tac >> qpat_x_assum `!vs. ~CL_Semantics_SpineFit L rho (h::Fs) vs`
       (qspec_then `x::vs` mp_tac) >> simp [CL_Semantics_SpineFit_def]) >>
  Cases_on `u` >>
  fs [CL_Semantics_idxSet_def, CL_Semantics_teleOfFields_cons,
      CL_SetTheory_Tower_towerSet_def, CL_SetTheory_sigmaSet_zero,
      CL_SetTheory_sigmaSet_pos, CL_SetTheory_mem_truthVal,
      CL_SetTheory_mem_sigmaPairs] >> metis_tac []
QED
