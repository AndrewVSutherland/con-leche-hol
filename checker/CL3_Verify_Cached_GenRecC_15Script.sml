Theory CL3_Verify_Cached_GenRecC_15
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CLT_Kernel_Env CLT_Kernel_ExprOps CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2
  CL3_Verify_Cached_GenRecC_3 CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5
  CL3_Verify_Cached_GenRecC_6 CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8
  CL3_Verify_Cached_GenRecC_9 CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11
  CL3_Verify_Cached_GenRecC_12 CL3_Verify_Cached_GenRecC_13 CL3_Verify_Cached_GenRecC_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.tyClosed_of_not_hasFvar  Verify_Cached_GenRecC.lean:508 *)
Theorem CL_Cached_tyClosed_of_not_hasFvar:
  !(cv:CL_ConstantVal). ~CL_Expr_hasFvar cv.type ==> CL_Cached_TyClosed cv
Proof
  rw [CL_Cached_TyClosed_def] >>
  irule CL_Expr_WScoped_of_not_hasFvar >>
  first_assum ACCEPT_TAC
QED
