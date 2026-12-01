Theory CL3_Model_Inductives_BlockRecTyping_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Core CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_BlockRecTyping_1 CL3_Model_Inductives_BlockRecTyping_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.spineFit_split_three  Model_Inductives_BlockRecTyping.lean:167 *)
Theorem CL_Model_spineFit_split_three:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Ds:CL_Term_Term list) (rho:num -> 'V) (ys:'V list) (rp:num) (nI:num).
       LENGTH Ds = rp + nI + 1 ==>
       CL_Semantics_SpineFit L rho Ds ys ==>
       (?(xs:'V list) (is:'V list) (mj:'V).
          ys = xs ++ (is ++ [mj]) /\
          LENGTH xs = rp /\
          LENGTH is = nI /\
          CL_Semantics_SpineFit L rho (TAKE rp Ds) xs /\
          CL_Semantics_SpineFit L (CL_Semantics_consList xs rho) (TAKE nI (DROP rp Ds)) is /\
          L.Mem mj
            (CL_Semantics_interp L (CL_Semantics_consList is (CL_Semantics_consList xs rho))
               (CL_List_getD (DROP rp Ds) nI CL_Term_instInhabitedTerm))))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> rpt disch_tac >>
  ‘LENGTH (DROP rp Ds) = nI + 1’ by (simp [LENGTH_DROP] >> decide_tac) >>
  qabbrev_tac ‘mid = TAKE nI (DROP rp Ds)’ >>
  qabbrev_tac ‘last = CL_List_getD (DROP rp Ds) nI CL_Term_instInhabitedTerm’ >>
  ‘DROP rp Ds = mid ++ [last]’ by
    (unabbrev_all_tac >> irule CL_Model_list_drop_last >> simp []) >>
  ‘CL_Semantics_SpineFit L rho (TAKE rp Ds ++ (mid ++ [last])) ys’ by
    (qpat_x_assum ‘DROP rp Ds = mid ++ [last]’ (fn th => ONCE_REWRITE_TAC [SYM th]) >>
     simp [TAKE_DROP]) >>
  drule_then (fn split =>
    qpat_x_assum ‘CL_Semantics_SpineFit L rho (TAKE rp Ds ++ (mid ++ [last])) ys’
      (Q.X_CHOOSE_THEN ‘xs’ (Q.X_CHOOSE_THEN ‘rest’ strip_assume_tac) o MATCH_MP split) >>
    qpat_x_assum ‘CL_Semantics_SpineFit L (CL_Semantics_consList xs rho) (mid ++ [last]) rest’
      (Q.X_CHOOSE_THEN ‘is’ (Q.X_CHOOSE_THEN ‘mjs’ strip_assume_tac) o MATCH_MP split))
    CL_Semantics_spineFit_append_inv >>
  ‘LENGTH xs = LENGTH (TAKE rp Ds)’ by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  ‘LENGTH is = LENGTH mid’ by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  ‘LENGTH mjs = LENGTH [last]’ by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  ‘LENGTH mjs = 1’ by fs [] >>
  drule_then (Q.X_CHOOSE_THEN ‘mj’ SUBST_ALL_TAC) CL_Model_list_eq_singleton >>
  ‘rp <= LENGTH Ds /\ nI <= LENGTH (DROP rp Ds)’ by decide_tac >>
  qexistsl_tac [‘xs’, ‘is’, ‘mj’] >>
  unabbrev_all_tac >> fs [LENGTH_TAKE_EQ, CL_Semantics_SpineFit_def]
QED
