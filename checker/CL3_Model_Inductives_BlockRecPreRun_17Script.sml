Theory CL3_Model_Inductives_BlockRecPreRun_17
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CLT_Model_Currency CLT_SetTheory_Derive_TypeU CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.fieldsOkB_zero_of_spineGrading  Model_Inductives_BlockRecPreRun.lean:1546 *)
Theorem CL_Model_fieldsOkB_zero_of_spineGrading:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(L1:CL_Term_Term list) (sigma:num -> 'V).
       (!(l:num).
          l < LENGTH L1 ==>
          (!(ys:'V list).
             CL_Semantics_SpineFit L sigma (TAKE l L1) ys ==>
             CL_Model_WellDenotedTy L (CL_Semantics_consList ys sigma)
               (CL_List_getD L1 l CL_Term_instInhabitedTerm))) ==>
       CL_Semantics_FieldsOkB L 0 sigma L1)
Proof
  gen_tac >> disch_tac >> Induct_on `L1`
  >- simp [CL_Semantics_FieldsOkB_def]
  >> rpt gen_tac >> disch_tac
  >> `CL_Model_WellDenotedTy L sigma h` by
    (qpat_x_assum `!l. _` (qspec_then `0` mp_tac)
     >> simp [] >> disch_then (qspec_then `[]` mp_tac)
     >> simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def,
              CLT_PreludeTheory.CL_List_getD_def, oEL_def, CLT_PreludeTheory.CL_Option_getD_def])
  >> fs [CL_Semantics_FieldsOkB_def, CL_Model_WellDenotedTy_def]
  >> rpt strip_tac >> first_x_assum irule
  >> rpt strip_tac
  >> qpat_x_assum `!l. _` (qspec_then `SUC l` mp_tac)
  >> simp [] >> disch_then (qspec_then `a::ys` mp_tac)
  >> simp [TAKE_def, CL_Semantics_SpineFit_def, CL_Semantics_consList_def,
           CLT_PreludeTheory.CL_List_getD_def, oEL_def]
QED
