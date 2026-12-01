Theory CL3_Model_Inductives_GenRecRules_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_Model_Inductives_GenRecRules_1 CL3_Model_Inductives_GenRecRules_2 CL3_Model_Inductives_GenRecRules_3
  CL3_Model_Inductives_GenRecRules_4 CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_6
  CL3_Model_Inductives_GenRecRules_7 CL3_Model_Inductives_GenRecRules_8 CL3_Model_Inductives_GenRecRules_9
  CL3_Model_Inductives_GenRecRules_10 CL3_Model_Inductives_GenRecRules_11
  CL3_Model_Inductives_GenRuleSyn_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem CL_dropLast_eq_FRONT[local]:
  !l. l <> [] ==> CL_List_dropLast l = FRONT l
Proof
  Induct_on `l` >> simp [] >> Cases_on `l` >>
  fs [CL_List_dropLast_def, FRONT_DEF, FRONT_CONS]
QED

(* Lean: ConLeche.Model.map_dropLast_getLastD  Model_Inductives_GenRecRules.lean:727 *)
Theorem CL_Model_map_dropLast_getLastD:
  !(f:'alpha -> 'beta) (d:'alpha) (l:'alpha list).
    l <> [] ==> MAP f (CL_List_dropLast l) ++ [f (CL_Model_GenRuleSyn_getLastD l d)] = MAP f l
Proof
  rpt strip_tac >>
  simp [CL_dropLast_eq_FRONT, CL_Model_GenRuleSyn_getLastD_def] >>
  drule APPEND_FRONT_LAST >>
  disch_then (mp_tac o AP_TERM ``MAP (f:'alpha -> 'beta)``) >>
  simp [MAP_APPEND]
QED
