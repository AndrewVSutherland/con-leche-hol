Theory CL3_Verify_Cached_Grind_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Cached_StateC
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.triple_iff_run  Verify_Cached_Grind.lean:86 *)
Theorem CL_Cached_triple_iff_run:
  !(s0:CL_Cached_CState) (c:CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except) (Q:'beta -> CL_Cached_CState -> bool).
    CL_Triple_CheckCM c (\(s:CL_Cached_CState). s = s0) (\(v:'beta) (s':CL_Cached_CState). Q v s') <=>
      (!(v':'beta) (s':CL_Cached_CState). c s0 = CL_Except_ok (v', s') ==> Q v' s')
Proof
  simp [CL_Triple_CheckCM_def]
QED
