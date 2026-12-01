Theory CL3_Verify_Cached_SimC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.prod_beq  Verify_Cached_SimC.lean:57 *)
Theorem CL_Cached_prod_beq:
  !(a:'alpha) (c:'alpha) (b:'beta) (d:'beta). (a, b) = (c, d) <=> a = c /\ b = d
Proof
  simp [PAIR_EQ]
QED
