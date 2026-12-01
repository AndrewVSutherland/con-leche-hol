Theory CL3_Model_BasisLfp_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_SetTheory_Derive_Pt_1 CLT_Term_Syntax CLT_SetTheory_Derive_Pt CLT_Kernel_Name CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Core CLT_Semantics_Interp CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_SetTheory_Derive_LfpFam_1 CL3_SetTheory_Derive_LfpFam_2
  CL3_SetTheory_Derive_LfpFam_3 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Model_BasisLfp_1 CL3_Model_BasisLfp_2 CL3_Model_BasisLfp_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.app_lfp0_Φ  Model_BasisLfp.lean:89 *)
Theorem CL_Model_app_lfp0_Phi:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nm:CL_Name) (w:(CL_Name -> num) -> num) (FF:'V -> 'V) (inj:num -> 'V list -> 'V) (n:num) (cn:num -> CL_Name) (flds:num -> CL_Term_Term list) (psi:CL_Name -> num) (rhop:num -> 'V) (X:num -> 'V) (c:num).
       CL_SetTheory_app L ((CL_Model_lfp0 L nm w FF inj n cn flds).Phi psi rhop X c) (CL_SetTheory_pt L) =
         FF (CL_SetTheory_app L (X 0) (CL_SetTheory_pt L)))
Proof
  simp [CL_Model_lfp0_def, CL_SetTheory_app_famOf,
        CL_SetTheory_pt_mem_unitSet]
QED

Theorem basisLfp_count_list_one[local]:
  COUNT_LIST 1 = [0]
Proof
  PURE_REWRITE_TAC [ONE, COUNT_LIST_def, MAP] >> REFL_TAC
QED

(* Lean: ConLeche.Model.lfp0_frame  Model_BasisLfp.lean:93 *)
Theorem CL_Model_lfp0_frame:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nm:CL_Name) (w:(CL_Name -> num) -> num) (FF:'V -> 'V) (inj:num -> 'V list -> 'V) (n:num) (cn:num -> CL_Name) (flds:num -> CL_Term_Term list) (psi:CL_Name -> num) (rhop:num -> 'V) (X:num -> 'V).
       CL_Model_LfpDatum_frame L (CL_Model_lfp0 L nm w FF inj n cn flds) psi rhop X =
         CL_Semantics_cons (CL_SetTheory_app L (X 0) (CL_SetTheory_pt L)) rhop)
Proof
  simp [CL_Model_LfpDatum_frame_def, CL_Model_LfpDatum_holeVal_def,
        CL_Model_lfp0_def, CL_Semantics_consList_cons, CL_Semantics_consList_nil,
        CL_Model_holeFam_def, CL_Semantics_tupW_zero, basisLfp_count_list_one]
QED
