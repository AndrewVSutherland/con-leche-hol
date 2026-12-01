Theory CL3_Model_Inductives_TargetDefeqTie_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Core CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_TargetDefeqTie_1 CL3_Model_Inductives_TargetDefeqTie_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.keyFrame_eq_of_params  Model_Inductives_TargetDefeqTie.lean:417 *)
Theorem CL_Model_keyFrame_eq_of_params:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(dsa1:CL_Term_Term list) (dsa2:CL_Term_Term list) (hi:num) (rho:num -> 'V).
       MAP (CL_Semantics_interp L rho) dsa1 = MAP (CL_Semantics_interp L rho) dsa2 ==>
       CL_Model_keyFrame L dsa1 hi rho = CL_Model_keyFrame L dsa2 hi rho)
Proof
  rw [CL_Model_keyFrame_def]
QED
