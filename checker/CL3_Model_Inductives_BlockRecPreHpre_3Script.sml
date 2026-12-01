Theory CL3_Model_Inductives_BlockRecPreHpre_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Core CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3
  CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6
  CL3_Model_Inductives_BlockRecPreHpre_1 CL3_Model_Inductives_BlockRecPreHpre_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.consList_eq_chainFrame  Model_Inductives_BlockRecPreHpre.lean:176 *)
Theorem CL_Model_consList_eq_chainFrame:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (tup:'V list).
       LENGTH tup = KK ==>
       (!(rho:num -> 'V).
          CL_Semantics_consList tup rho =
            CL_Semantics_chainFrame KK (\(c:num). CL_List_getD tup c (CL_SetTheory_pt L)) rho))
Proof
  rpt strip_tac >>
  `MAP (\c. CL_List_getD tup c (CL_SetTheory_pt L)) (COUNT_LIST KK) = tup` by
    (simp [LIST_EQ_REWRITE, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST,
           CLT_PreludeTheory.CL_List_getD_def, CLT_PreludeTheory.CL_Option_getD_def,
           oEL_THM]) >>
  simp [CL_Semantics_chainFrame_def]
QED
