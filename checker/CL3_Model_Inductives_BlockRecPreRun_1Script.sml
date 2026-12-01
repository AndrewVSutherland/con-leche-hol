Theory CL3_Model_Inductives_BlockRecPreRun_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CLT_Term_Syntax CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Core
  CLT_Kernel_Env CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockData.DeclaredFit.length_eq  Model_Inductives_BlockRecPreRun.lean:68 *)
Theorem CL_Model_BlockData_DeclaredFit_length_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(d:'V CL_Model_BlockData) (psi:CL_Name -> num) (rhop:num -> 'V) (t:'V) (c:num) (j:num) (fs:'V list).
       CL_Model_BlockData_DeclaredFit L d psi rhop t c j fs ==>
       LENGTH fs = LENGTH (CL_List_getD (CL_Model_BlockData_Fss d c psi) j []))
Proof
  rw[CL_Model_BlockData_DeclaredFit_def] >> metis_tac[CL_Semantics_SpineFit_length_eq]
QED
