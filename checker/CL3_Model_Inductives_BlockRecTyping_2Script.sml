Theory CL3_Model_Inductives_BlockRecTyping_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.list_drop_last  Model_Inductives_BlockRecTyping.lean:156 *)
(* The instance [Inhabited alpha] is rendered as a universally quantified default element dflt. *)
Theorem CL_Model_list_drop_last:
  !(dflt:'alpha) (l:'alpha list) (n:num).
    LENGTH l = n + 1 ==>
    l = TAKE n l ++ [CL_List_getD l n dflt]
Proof
  rpt gen_tac >> strip_tac >>
  `?z. DROP n l = [z]` by
    (rewrite_tac [GSYM LENGTH_EQ_1] >> simp []) >>
  `n < LENGTH l` by decide_tac >>
  `EL n l = z` by metis_tac [HD_DROP, HD] >>
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM] >>
  metis_tac [TAKE_DROP]
QED
