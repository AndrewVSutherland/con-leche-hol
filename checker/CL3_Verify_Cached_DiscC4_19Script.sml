Theory CL3_Verify_Cached_DiscC4_19
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_DiscC4_1 CL3_Verify_Cached_DiscC4_2
  CL3_Verify_Cached_DiscC4_3 CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6 CL3_Verify_Cached_DiscC4_7
  CL3_Verify_Cached_DiscC4_9 CL3_Verify_Cached_DiscC4_10 CL3_Verify_Cached_DiscC4_11
  CL3_Verify_Cached_DiscC4_12 CL3_Verify_Cached_DiscC4_13 CL3_Verify_Cached_DiscC4_14
  CL3_Verify_Cached_DiscC4_15 CL3_Verify_Cached_DiscC4_16 CL3_Verify_Cached_DiscC4_17
  CL3_Verify_Cached_DiscC4_18
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.CoreFns.ioView_whnf  Verify_Cached_DiscC4.lean:783 *)
Theorem CL_Cached_CoreFns_ioView_whnf_CheckM:
  !(r:CL_CoreFns_CheckM) (d:num) (e:CL_Expr). (CL_CoreFns_ioView_CheckM r).whnf d e = r.whnf d e
Proof
  simp [CL_CoreFns_ioView_CheckM_def]
QED

(* Lean: ConLeche.Cached.CoreFns.ioView_infer  Verify_Cached_DiscC4.lean:786 *)
Theorem CL_Cached_CoreFns_ioView_infer_CheckM:
  !(r:CL_CoreFns_CheckM) (d:num) (e:CL_Expr). (CL_CoreFns_ioView_CheckM r).infer d e = r.inferIO d e
Proof
  simp [CL_CoreFns_ioView_CheckM_def]
QED
