Theory CL3_Model_Inductives_TargetCallLand_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Kernel_Name CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core
  CLT_SetTheory_Derive_Empty CL_SetTheory_Derive_Empty_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Env_LfpAcc_1 CL3_Model_Env_LfpAcc_2
  CL3_Model_Env_LfpAcc_3 CL3_Model_Env_LfpAcc_4 CL3_Model_Env_LfpAcc_5 CL3_Model_Env_LfpAcc_6
  CL3_Model_Env_LfpAcc_7 CL3_Model_Env_LfpAcc_8 CL3_Model_Inductives_TargetCallLand_1
  CL3_Model_Inductives_TargetCallLand_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.holeVal_foldl_mem  Model_Inductives_TargetCallLand.lean:105 *)
Theorem CL_Model_holeVal_foldl_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (mm:num) (psi:CL_Name -> num) (rhop:num -> 'V) (Y:num -> 'V) (is:'V list).
       LENGTH is = LENGTH (D.ids mm psi) ==>
       FOLDL (CL_SetTheory_app L) (CL_Model_LfpDatum_holeVal L D psi rhop Y mm) is <> CL_SetTheory_pt L ==>
       (!(y:'V).
          L.Mem y (FOLDL (CL_SetTheory_app L) (CL_Model_LfpDatum_holeVal L D psi rhop Y mm) is) ==>
          CL_Semantics_SpineFit L rhop (D.ids mm psi) is /\
          L.Mem y (CL_SetTheory_app L (Y mm) (CL_Semantics_tupW L (D.u mm psi) is))))
Proof
  rpt strip_tac >> fs [CL_Model_LfpDatum_holeVal_def] >>
  drule_then
    (qspecl_then [‘rhop’, ‘D.ids mm psi’, ‘is’,
      ‘\vs. CL_SetTheory_app L (Y mm) (CL_Semantics_tupW L (D.u mm psi) vs)’] mp_tac)
    CL_Model_holeFam_foldl_full >>
  fs [] >> strip_tac >> fs [] >> metis_tac [CL_SetTheory_not_mem_empty]
QED
