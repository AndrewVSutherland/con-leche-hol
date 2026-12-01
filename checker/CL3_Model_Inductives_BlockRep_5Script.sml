Theory CL3_Model_Inductives_BlockRep_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CL_Semantics_Sat_1 CLT_Semantics_Sat CLT_SetTheory_Core CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockData.satOfSpine  Model_Inductives_BlockRep.lean:369 *)
Theorem CL_Model_BlockData_satOfSpine:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(d:'V CL_Model_BlockData) (psi:CL_Name -> num) (rho:num -> 'V) (ass:'V list).
       CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi) ass ==>
       CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) (CL_Semantics_consList ass rho))
Proof
  rpt strip_tac >>
  qspecl_then [`L`] mp_tac CL_Model_sat_of_spineFit >>
  simp [] >>
  disch_then (qspecl_then [`CL_Model_BlockData_params d psi`, `ass`, `[]`, `rho`] mp_tac) >>
  simp [CL_Semantics_Sat_nil]
QED
