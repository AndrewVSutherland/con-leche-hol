Theory CL3_Verify_Cached_SimC_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_Verify_Cached_SimC_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.list_beq_cons  Verify_Cached_SimC.lean:102 *)
Theorem CL_Cached_list_beq_cons:
  !(a:'alpha) (b:'alpha) (ass:'alpha list) (bs:'alpha list). a :: ass = b :: bs <=> a = b /\ ass = bs
Proof
  simp []
QED

(* Lean: ConLeche.Cached.list_beq_nil_cons  Verify_Cached_SimC.lean:105 *)
Theorem CL_Cached_list_beq_nil_cons:
  !(b:'alpha) (bs:'alpha list). ~([] = b :: bs)
Proof
  simp []
QED

(* Lean: ConLeche.Cached.list_beq_cons_nil  Verify_Cached_SimC.lean:108 *)
Theorem CL_Cached_list_beq_cons_nil:
  !(a:'alpha) (ass:'alpha list). ~(a :: ass = [])
Proof
  simp []
QED
