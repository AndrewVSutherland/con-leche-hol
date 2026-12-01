Theory CL3_Model_Inductives_BlockRecPreRun_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Level
  CLT_Kernel_Name CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_BlockRec
  CL3_Verify_Inductives_DirectGen_1 CL3_Verify_Inductives_DirectGen_2 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_4 CL3_Model_Inductives_BlockRecPreRun_5
  CL3_Model_Inductives_BlockRecPreRun_6 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_8 CL3_Model_Inductives_BlockRecPreRun_9
  CL3_Model_Inductives_BlockRecPreRun_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockLargeElim_counting  Model_Inductives_BlockRecPreRun.lean:900 *)
Theorem CL_Model_blockLargeElim_counting:
  !(q:CL_BlockShape) (nested:bool).
    CL_blockLargeElimAllowed q nested ==>
    (!(psi:CL_Name -> num).
       CL_Level_eval psi q.resSort = 0 ==>
       q.large /\ CL_BlockShape_k q = 1 /\ ~nested /\ CL_BlockShape_numCtors q <= 1)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  gvs[CL_blockLargeElimAllowed_def] >>
  imp_res_tac CL_Level_isNeverZero_sound >>
  first_x_assum (qspec_then `psi` mp_tac) >> simp[]
QED
