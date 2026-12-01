Theory CL3_Model_Inductives_BlockRecIdxConv_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude CLT_Term_Syntax
  CLT_Term_Subst CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.liftDomsK_getD  Model_Inductives_BlockRecIdxConv.lean:62 *)
Theorem CL_Model_liftDomsK_getD:
  !(KK:num) (k:num) (Ds:CL_Term_Term list) (l:num).
    l < LENGTH Ds ==>
    CL_List_getD (CL_Model_liftDomsK KK k Ds) l CL_Term_instInhabitedTerm =
      CL_Term_Term_liftN KK (CL_List_getD Ds l CL_Term_instInhabitedTerm) (k + l)
Proof
  gen_tac >> Induct_on ‘Ds’ >> simp [] >>
  rpt gen_tac >> Cases_on ‘l’ >>
  fs [CL_Model_liftDomsK_def, CL_List_getD_def, CL_Option_getD_def, oEL_def] >>
  strip_tac >> first_x_assum (qspecl_then [‘k + 1’, ‘n’] mp_tac) >>
  simp [ADD1]
QED
