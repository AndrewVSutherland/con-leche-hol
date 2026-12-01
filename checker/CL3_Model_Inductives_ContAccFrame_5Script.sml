Theory CL3_Model_Inductives_ContAccFrame_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_SetTheory_Derive_Graphs
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Env CLT_Rules_Rel CLT_Kernel_Level CLT_SetTheory_Core
  CLT_SetModel_TupleTower CLT_Term_Syntax CLT_Semantics_Interp CL3_Model_Inductives_ContWalk_1
  CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3 CL3_Model_Inductives_ContWalk_4
  CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6 CL3_Model_Inductives_ContWalk_7
  CL3_Model_Inductives_ContWalk_8 CL3_Model_Inductives_ContWalk_9 CL3_Model_Inductives_ContWalk_10
  CL3_Model_Inductives_ContWalk_11 CL3_Model_Inductives_ContWalk_12 CL3_Model_Inductives_ContWalk_13
  CL3_Model_Inductives_ContWalk_14 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Kernel_Inductives_Positivity_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Verify_Inductives_NestContInv_1
  CL3_Verify_Inductives_NestContInv_2 CL3_Kernel_CheckerBase_1 CL3_SetModel_Access_1 CL3_SetModel_Access_3
  CL3_SetModel_Access_5 CL3_SetModel_Access_7 CL3_SetModel_Access_9 CL3_Model_Inductives_ContAccFrame_1
  CL3_Model_Inductives_ContAccFrame_2 CL3_Model_Inductives_ContAccFrame_3 CL3_Model_Inductives_ContAccFrame_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.frame_mixT_grp  Model_Inductives_ContAccFrame.lean:455 *)
Theorem CL_Model_frame_mixT_grp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (D:'V CL_Model_LfpDatum).
       LENGTH D.names = D.k ==>
       (!(ctx:CL_NestCtx) (us:CL_Level list) (hi:num) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list).
          CL_Model_GrpWf env ctx D hi us ds grp ==>
          (!(psi:CL_Name -> num) (rhop:num -> 'V) (CC:num -> 'V) (Y:num -> 'V).
             CL_Model_LfpDatum_frame L D psi rhop (CL_SetTheory_mixT (CL_Model_InGrp D grp) CC Y) =
               CL_Model_LfpDatum_frame L D psi rhop Y)))
Proof
  rpt strip_tac
  >> `!i. i < D.k ==> CL_Model_InGrp D grp i` by
    (mp_tac (Q.SPECL [`D`, `grp`] CL_Model_inGrp_of_lt) >>
     fs [CL_Model_GrpWf_def])
  >> simp [CL_Model_LfpDatum_frame_def]
  >> AP_THM_TAC >> AP_TERM_TAC
  >> irule MAP_CONG
  >> simp [MEM_COUNT_LIST, CL_Model_LfpDatum_holeVal_def, CL_SetTheory_mixT_def]
QED

(* Lean: ConLeche.Model.hfits_mixT_grp  Model_Inductives_ContAccFrame.lean:469 *)
Theorem CL_Model_hfits_mixT_grp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (D:'V CL_Model_LfpDatum).
       LENGTH D.names = D.k ==>
       (!(ctx:CL_NestCtx) (us:CL_Level list) (hi:num) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list).
          CL_Model_GrpWf env ctx D hi us ds grp ==>
          (!(psi:CL_Name -> num) (rhop:num -> 'V) (CC:num -> 'V) (Y:num -> 'V) (t:'V) (c:num) (j:num) (fs:'V list).
             CL_Model_LfpDatum_HFits L D psi rhop (CL_SetTheory_mixT (CL_Model_InGrp D grp) CC Y) t c j fs <=>
               CL_Model_LfpDatum_HFits L D psi rhop Y t c j fs)))
Proof
  rpt strip_tac
  >> `CL_Model_LfpDatum_frame L D psi rhop
        (CL_SetTheory_mixT (CL_Model_InGrp D grp) CC Y) =
      CL_Model_LfpDatum_frame L D psi rhop Y` by
       (irule CL_Model_frame_mixT_grp >> metis_tac [])
  >> simp [CL_Model_LfpDatum_HFits_def]
QED
