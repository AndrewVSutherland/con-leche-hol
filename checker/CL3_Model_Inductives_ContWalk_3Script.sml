Theory CL3_Model_Inductives_ContWalk_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CL_Kernel_Name_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_ContWalk_1 CL3_Model_Inductives_ContWalk_2 CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem idxOf_EL_distinct[local]:
  !xs (i:num). ALL_DISTINCT xs /\ i < LENGTH xs ==>
    CL_List_idxOf (EL i xs) xs = i
Proof
  Induct >> simp [] >> gen_tac >> Cases_on `i` >>
  simp [EL, CL_List_idxOf_def, GSYM ADD1] >> strip_tac >>
  `h <> EL n xs` by metis_tac [EL_MEM] >> simp []
QED

(* Lean: ConLeche.Model.idxOf_member  Model_Inductives_ContWalk.lean:163 *)
Theorem CL_Model_idxOf_member:
  !(D:'V CL_Model_LfpDatum).
    ALL_DISTINCT D.names ==>
    LENGTH D.names = D.k ==>
    (!(mm:num). mm < D.k ==> CL_List_idxOf (CL_Model_LfpDatum_member D mm) D.names = mm)
Proof
  rpt strip_tac >>
  `mm < LENGTH D.names` by metis_tac [] >>
  simp [CL_Model_LfpDatum_member_def, CL_List_getD_def, oEL_THM,
        CL_Option_getD_def, idxOf_EL_distinct]
QED
