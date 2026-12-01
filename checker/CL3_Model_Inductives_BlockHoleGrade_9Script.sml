Theory CL3_Model_Inductives_BlockHoleGrade_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_Term_Subst CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Env_LfpHoleOp_1 CL3_Model_Env_LfpHoleOp_2 CL3_Model_Env_LfpHoleOp_3 CL3_Model_Env_LfpHoleOp_4
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3
  CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6
  CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9
  CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12
  CL3_Semantics_Tower_BlockTower_13 CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15
  CL3_Semantics_Tower_BlockTower_16 CL3_Semantics_Tower_BlockTower_17 CL3_Model_Inductives_BlockHoleGrade_1
  CL3_Model_Inductives_BlockHoleGrade_2 CL3_Model_Inductives_BlockHoleGrade_3
  CL3_Model_Inductives_BlockHoleGrade_4 CL3_Model_Inductives_BlockHoleGrade_5
  CL3_Model_Inductives_BlockHoleGrade_6 CL3_Model_Inductives_BlockHoleGrade_7
  CL3_Model_Inductives_BlockHoleGrade_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockData.absE_congr  Model_Inductives_BlockHoleGrade.lean:807 *)
Theorem CL_Model_BlockData_absE_congr:
  !(d:'V CL_Model_BlockData) (d':'V CL_Model_BlockData) (psi:CL_Name -> num) (psi':CL_Name -> num) (c:num) (j:num).
    d.k = d'.k ==>
    CL_List_getD (CL_Model_BlockData_Ess d c psi) j [] =
      CL_List_getD (CL_Model_BlockData_Ess d' c psi') j [] ==>
    LENGTH (CL_List_getD (CL_Model_BlockData_Fss d c psi) j []) =
      LENGTH (CL_List_getD (CL_Model_BlockData_Fss d' c psi') j []) ==>
    CL_Model_BlockData_absE d psi c j = CL_Model_BlockData_absE d' psi' c j
Proof
  rpt strip_tac >> asm_simp_tac bool_ss [CL_Model_BlockData_absE_def]
QED

(* Lean: ConLeche.Model.LfpDatum.holeChains_congr  Model_Inductives_BlockHoleGrade.lean:816 *)
Theorem CL_Model_LfpDatum_holeChains_congr:
  !(D:'V CL_Model_LfpDatum) (D':'V CL_Model_LfpDatum) (psi:CL_Name -> num) (psi':CL_Name -> num).
    D.k = D'.k ==>
    (!(m:num). D.u m psi = D'.u m psi') ==>
    (!(c:num). D.ids c psi = D'.ids c psi') ==>
    (!(c:num). D.nctors c = D'.nctors c) ==>
    (!(c:num) (j:num). D.fields psi c j = D'.fields psi' c j) ==>
    (!(c:num) (j:num). D.resIdx psi c j = D'.resIdx psi' c j) ==>
    CL_Model_LfpDatum_holeChains D psi = CL_Model_LfpDatum_holeChains D' psi'
Proof
  rpt strip_tac >>
  `!c. D.fields psi c = D'.fields psi' c` by
    asm_simp_tac bool_ss [FUN_EQ_THM] >>
  `!c. D.resIdx psi c = D'.resIdx psi' c` by
    asm_simp_tac bool_ss [FUN_EQ_THM] >>
  `CL_Model_LfpDatum_holeTm D psi = CL_Model_LfpDatum_holeTm D' psi'` by
    asm_simp_tac bool_ss [FUN_EQ_THM, CL_Model_LfpDatum_holeTm_def] >>
  asm_simp_tac bool_ss [CL_Model_LfpDatum_holeChains_def]
QED
