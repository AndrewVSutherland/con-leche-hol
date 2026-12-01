Theory CL3_Model_Inductives_TargetNodeList_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core CLT_SetModel_TupleTower CLT_Term_Syntax CLT_Semantics_Interp
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Model_Inductives_TargetNodeList_1 CL3_Model_Inductives_TargetNodeList_2
  CL3_Model_Inductives_TargetNodeList_3 CL3_Model_Inductives_TargetNodeList_4
  CL3_Model_Inductives_TargetNodeList_5 CL3_Model_Inductives_TargetNodeList_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.LfpDatum.frame_congr_members  Model_Inductives_TargetNodeList.lean:248 *)
Theorem CL_Model_LfpDatum_frame_congr_members:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V) (X:num -> 'V) (X':num -> 'V).
       (!(m:num). m < D.k ==> X m = X' m) ==>
       CL_Model_LfpDatum_frame L D psi rhop X = CL_Model_LfpDatum_frame L D psi rhop X')
Proof
  rpt strip_tac >>
  simp [CL_Model_LfpDatum_frame_def] >> AP_THM_TAC >> AP_TERM_TAC >>
  irule MAP_CONG >> simp [MEM_COUNT_LIST] >>
  rw [CL_Model_LfpDatum_holeVal_def]
QED

(* Lean: ConLeche.Model.LfpDatum.hfits_congr_members  Model_Inductives_TargetNodeList.lean:260 *)
Theorem CL_Model_LfpDatum_hfits_congr_members:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V) (X:num -> 'V) (X':num -> 'V).
       (!(m:num). m < D.k ==> X m = X' m) ==>
       (!(t:'V) (c:num) (j:num) (fs:'V list).
          CL_Model_LfpDatum_HFits L D psi rhop X t c j fs <=>
            CL_Model_LfpDatum_HFits L D psi rhop X' t c j fs))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule CL_Model_LfpDatum_frame_congr_members >>
  disch_then (drule_then (fn th => simp [CL_Model_LfpDatum_HFits_def, th]))
QED

(* Lean: ConLeche.Model.getD_mem_of_lt  Model_Inductives_TargetNodeList.lean:274 *)
Theorem CL_Model_getD_mem_of_lt:
  !(ns:CL_PosTree list) (b:num).
    0 < b ==> b <= LENGTH ns ==> MEM (CL_List_getD ns (b - 1) CL_instInhabitedPosTree) ns
Proof
  rpt strip_tac >>
  `b - 1 < LENGTH ns` by intLib.ARITH_TAC >>
  simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def, EL_MEM]
QED
