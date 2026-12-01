Theory CL3_Verify_Cached_GenRecC_23
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Verify_Shift CL3_Verify_Cached_GenRecC_1
  CL3_Verify_Cached_GenRecC_2 CL3_Verify_Cached_GenRecC_3 CL3_Verify_Cached_GenRecC_4
  CL3_Verify_Cached_GenRecC_5 CL3_Verify_Cached_GenRecC_6 CL3_Verify_Cached_GenRecC_7
  CL3_Verify_Cached_GenRecC_8 CL3_Verify_Cached_GenRecC_9 CL3_Verify_Cached_GenRecC_10
  CL3_Verify_Cached_GenRecC_11 CL3_Verify_Cached_GenRecC_12 CL3_Verify_Cached_GenRecC_13
  CL3_Verify_Cached_GenRecC_14 CL3_Verify_Cached_GenRecC_15 CL3_Verify_Cached_GenRecC_16
  CL3_Verify_Cached_GenRecC_17 CL3_Verify_Cached_GenRecC_18 CL3_Verify_Cached_GenRecC_19
  CL3_Verify_Cached_GenRecC_20 CL3_Verify_Cached_GenRecC_21 CL3_Verify_Cached_GenRecC_22
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.wscoped_zero_of_hasFvar_false  Verify_Cached_GenRecC.lean:738 *)
Theorem CL_Cached_wscoped_zero_of_hasFvar_false:
  !(e:CL_Expr). ~CL_Expr_hasFvar e ==> CL_Expr_WScoped 0 e
Proof
  metis_tac [CL_Expr_WScoped_of_not_hasFvar]
QED
