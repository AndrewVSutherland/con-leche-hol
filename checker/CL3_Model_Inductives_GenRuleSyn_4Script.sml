Theory CL3_Model_Inductives_GenRuleSyn_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_Model_Inductives_GenRuleSyn_1 CL3_Model_Inductives_GenRuleSyn_2 CL3_Model_Inductives_GenRuleSyn_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem genrulesyn_zip_range_map[local]:
  !(L:'alpha list) (oo:num) (dflt:'alpha).
    ZIP (GENLIST (\i. oo + i) (LENGTH L), L) =
    MAP (\s. (s, CL_List_getD L (s - oo) dflt))
      (GENLIST (\i. oo + i) (LENGTH L))
Proof
  rw [LIST_EQ_REWRITE] >>
  fs [LENGTH_ZIP_MIN, EL_ZIP, EL_MAP, CL_List_getD_def,
      oEL_THM, CL_Option_getD_def]
QED

Theorem genrulesyn_find_map[local]:
  !xs f p. FIND p (MAP f xs) = OPTION_MAP f (FIND (\x. p (f x)) xs)
Proof
  Induct >> simp [FIND_thm] >> rw []
QED

(* Lean: ConLeche.Model.find?_zip_range'  Model_Inductives_GenRuleSyn.lean:183 *)
Theorem CL_Model_findQ_zip_range':
  !(P:'alpha -> bool) (L:'alpha list) (oo:num) (dflt:'alpha).
    FIND (\(q:num # 'alpha). P (SND q)) (ZIP (GENLIST (\(i:num). oo + i) (LENGTH L), L)) =
    OPTION_MAP (\(s:num). (s, CL_List_getD L (s - oo) dflt))
      (FIND (\(s:num). P (CL_List_getD L (s - oo) dflt)) (GENLIST (\(i:num). oo + i) (LENGTH L)))
Proof
  rpt gen_tac >>
  ONCE_REWRITE_TAC [Q.SPECL [`L`, `oo`, `dflt`] genrulesyn_zip_range_map] >>
  simp [genrulesyn_find_map]
QED

(* Lean: ConLeche.Model.find?_zip_range  Model_Inductives_GenRuleSyn.lean:210 *)
Theorem CL_Model_findQ_zip_range:
  !(P:'alpha -> bool) (L:'alpha list) (dflt:'alpha).
    FIND (\(q:num # 'alpha). P (SND q)) (ZIP (COUNT_LIST (LENGTH L), L)) =
    OPTION_MAP (\(s:num). (s, CL_List_getD L s dflt))
      (FIND (\(s:num). P (CL_List_getD L s dflt)) (COUNT_LIST (LENGTH L)))
Proof
  `(I:num -> num) = (\i. i)` by simp [FUN_EQ_THM] >>
  rpt gen_tac >>
  qspecl_then [`P`, `L`, `0`, `dflt`] mp_tac CL_Model_findQ_zip_range' >>
  fs [COUNT_LIST_GENLIST]
QED
