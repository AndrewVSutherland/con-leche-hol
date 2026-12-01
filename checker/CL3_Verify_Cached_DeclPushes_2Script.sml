Theory CL3_Verify_Cached_DeclPushes_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_StateC CL3_Verify_Cached_DeclPushes_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.Yields.ofDecCases  Verify_Cached_DeclPushes.lean:98 *)
Theorem CL_Cached_Yields_ofDecCases:
  !(c:bool) (a:CL_Cached_CState -> (CL_CheckError, 'alpha # CL_Cached_CState) CL_Except)
    (b:CL_Cached_CState -> (CL_CheckError, 'alpha # CL_Cached_CState) CL_Except) (P:'alpha -> bool).
    (~c ==> CL_Cached_Yields a P) ==>
    (c ==> CL_Cached_Yields b P) ==>
    CL_Cached_Yields (if c then b else a) P
Proof
  Cases_on `c` >> simp []
QED
