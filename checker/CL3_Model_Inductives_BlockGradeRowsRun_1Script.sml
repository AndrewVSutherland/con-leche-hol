Theory CL3_Model_Inductives_BlockGradeRowsRun_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CL_Semantics_WellDenoted_1 CLT_Term_Syntax CLT_Semantics_WellDenoted CLT_Term_Subst
  CLT_SetTheory_Core CL3_Model_Inductives_BlockRecRule_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2
  CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5
  CL3_Semantics_Tower_BlockRecTower_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.wellDenoted_liftN_chainFrame  Model_Inductives_BlockGradeRowsRun.lean:43 *)
Theorem CL_Model_wellDenoted_liftN_chainFrame:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (a:num -> 'V) (rho:num -> 'V) (ws:'V list) (e:CL_Term_Term).
       CL_Semantics_WellDenoted L (CL_Semantics_consList ws (CL_Semantics_chainFrame KK a rho))
         (CL_Term_Term_liftN KK e (LENGTH ws)) <=>
         CL_Semantics_WellDenoted L (CL_Semantics_consList ws rho) e)
Proof
  gen_tac >> disch_tac >>
  drule_then (fn th => simp [CL_Semantics_WellDenoted_liftN,
                             CL_Semantics_chainFrame_def, LENGTH_COUNT_LIST, th])
    CL_Model_shiftE_consList_ih
QED
