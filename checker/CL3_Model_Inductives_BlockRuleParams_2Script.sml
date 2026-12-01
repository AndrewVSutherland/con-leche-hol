Theory CL3_Model_Inductives_BlockRuleParams_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Term_Subst CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2
  CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5
  CL3_Semantics_Tower_BlockRecTower_6 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRuleParams_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockIotaEqsAV_congr  Model_Inductives_BlockRuleParams.lean:66 *)
Theorem CL_Model_blockIotaEqsAV_congr:
  !(KK:num) (nCt:num -> num) (pdoms:num -> CL_Term_Term list) (pdoms':num -> CL_Term_Term list) (fdoms:num -> num -> CL_Term_Term list) (fdoms':num -> num -> CL_Term_Term list) (es:num -> num -> CL_Term_Term list) (es':num -> num -> CL_Term_Term list) (ihs:num -> num -> CL_Term_Term list) (ihs':num -> num -> CL_Term_Term list) (mk:num -> num -> CL_Term_Term) (mk':num -> num -> CL_Term_Term) (Rb:num -> num -> CL_Term_Term) (Rb':num -> num -> CL_Term_Term).
    (!(c:num). c < KK ==> pdoms c = pdoms' c) ==>
    (!(c:num).
       c < KK ==>
       (!(j:num).
          j < nCt c ==>
          fdoms c j = fdoms' c j /\
          es c j = es' c j /\
          ihs c j = ihs' c j /\
          mk c j = mk' c j /\
          Rb c j = Rb' c j)) ==>
    CL_Model_blockIotaEqsAV KK nCt pdoms fdoms es ihs mk Rb =
      CL_Model_blockIotaEqsAV KK nCt pdoms' fdoms' es' ihs' mk' Rb'
Proof
  rpt gen_tac >> rpt disch_tac >>
  simp [CL_Model_blockIotaEqsAV_def, CL_Semantics_iotaEqsAV_def] >>
  AP_TERM_TAC >>
  irule MAP_CONG >> simp [MEM_COUNT_LIST] >> rpt strip_tac >>
  irule MAP_CONG >> simp [MEM_COUNT_LIST] >> rpt strip_tac >>
  res_tac >> simp []
QED
