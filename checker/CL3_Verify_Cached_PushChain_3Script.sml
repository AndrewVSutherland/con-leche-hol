Theory CL3_Verify_Cached_PushChain_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_Verify_Cached_PushChain_1 CL3_Verify_Cached_PushChain_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.nodup_of_covering  Verify_Cached_PushChain.lean:293 *)
Theorem CL_Cached_nodup_of_covering:
  !(L:'a list) (M:'a list).
    ALL_DISTINCT M /\ (!x. MEM x M ==> MEM x L) /\ LENGTH L <= LENGTH M ==>
    ALL_DISTINCT L
Proof
  rpt strip_tac >>
  ‘set M SUBSET set L’ by simp [SUBSET_DEF] >>
  ‘CARD (set M) <= CARD (set L)’ by simp [CARD_SUBSET] >>
  ‘CARD (set M) = LENGTH M’ by simp [ALL_DISTINCT_CARD_LIST_TO_SET] >>
  ‘CARD (set L) <= LENGTH L’ by simp [CARD_LIST_TO_SET] >>
  irule CARD_LIST_TO_SET_ALL_DISTINCT >>
  metis_tac [LESS_EQ_TRANS, LESS_EQUAL_ANTISYM]
QED
