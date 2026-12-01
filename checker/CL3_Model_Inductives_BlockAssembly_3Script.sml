Theory CL3_Model_Inductives_BlockAssembly_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_Model_Inductives_BlockAssembly_1 CL3_Model_Inductives_BlockAssembly_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.nodup_getElem_ne  Model_Inductives_BlockAssembly.lean:358 *)
Theorem CL_Model_nodup_getElem_ne:
  !(L:'alpha list).
    ALL_DISTINCT L ==> (!(i:num) (j:num). i < LENGTH L ==> j < LENGTH L ==> i <> j ==> EL i L <> EL j L)
Proof
  metis_tac [ALL_DISTINCT_EL_IMP]
QED
