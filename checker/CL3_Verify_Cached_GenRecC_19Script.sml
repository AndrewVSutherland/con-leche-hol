Theory CL3_Verify_Cached_GenRecC_19
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Env
  CLT_Kernel_Env CLT3_Cached_StateC CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3
  CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Kernel_Env_1 CL3_Kernel_Env_2
  CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2 CL3_Verify_Cached_GenRecC_3
  CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5 CL3_Verify_Cached_GenRecC_6
  CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8 CL3_Verify_Cached_GenRecC_9
  CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11 CL3_Verify_Cached_GenRecC_12
  CL3_Verify_Cached_GenRecC_13 CL3_Verify_Cached_GenRecC_14 CL3_Verify_Cached_GenRecC_15
  CL3_Verify_Cached_GenRecC_16 CL3_Verify_Cached_GenRecC_17 CL3_Verify_Cached_GenRecC_18
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.CSOKAll  Verify_Cached_GenRecC.lean:626 *)
Definition CL_Cached_CSOKAll_def:
  (CL_Cached_CSOKAll : CL_CheckMode -> CL_Cached_CState -> bool) (mode:CL_CheckMode) (s:CL_Cached_CState) <=>
    !(env':CL_Env). CL_Cached_CSOK mode F env' s
End

(* Lean: ConLeche.Cached.CSOKAll.residue  Verify_Cached_GenRecC.lean:630 *)
Theorem CL_Cached_CSOKAll_residue:
  !(mode:CL_CheckMode) (s:CL_Cached_CState). CL_Cached_CSOKAll mode s ==> CL_Cached_CSOKF s
Proof
  simp [CL_Cached_CSOKAll_def] >> metis_tac [CL_Cached_CSOK_residue]
QED

(* Lean: ConLeche.Cached.CSOKAll.flushed  Verify_Cached_GenRecC.lean:632 *)
Theorem CL_Cached_CSOKAll_flushed:
  !(mode:CL_CheckMode) (s:CL_Cached_CState).
    CL_Cached_CSOKF s ==> CL_Cached_CSOKAll mode (CL_Cached_CState_flushed s)
Proof
  simp [CL_Cached_CSOKAll_def, CL_Cached_flushC_csok]
QED

(* Lean: ConLeche.Cached.csok_residue  Verify_Cached_GenRecC.lean:636 *)
Theorem CL_Cached_csok_residue:
  !(mode:CL_CheckMode) (env:CL_Env) (s:CL_Cached_CState). CL_Cached_CSOK mode F env s ==> CL_Cached_CSOKF s
Proof
  metis_tac [CL_Cached_CSOK_residue]
QED

(* Lean: ConLeche.Cached.csokF_flushed  Verify_Cached_GenRecC.lean:638 *)
Theorem CL_Cached_csokF_flushed:
  !(s:CL_Cached_CState). CL_Cached_CSOKF s ==> CL_Cached_CSOKF (CL_Cached_CState_flushed s)
Proof
  ACCEPT_TAC CL_Cached_CSOKF_flushed
QED
