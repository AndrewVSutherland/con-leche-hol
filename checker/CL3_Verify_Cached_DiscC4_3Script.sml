Theory CL3_Verify_Cached_DiscC4_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Cached_CoreC CLT_Kernel_ExprOps CL3_Verify_Cached_DiscC3_1 CL3_Verify_Cached_DiscC3_2
  CL3_Verify_Cached_DiscC3_3 CL3_Verify_Cached_DiscC3_4 CL3_Verify_Cached_DiscC3_5 CL3_Verify_Cached_DiscC3_6
  CL3_Verify_Cached_DiscC3_7 CL3_Verify_Cached_DiscC3_8 CL3_Verify_Cached_DiscC3_9 CL3_Verify_Cached_DiscC4_1
  CL3_Verify_Cached_DiscC4_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.mkAppRange_rest  Verify_Cached_DiscC4.lean:253 *)
Theorem CL_Cached_mkAppRange_rest:
  !(f:CL_Expr) (A:CL_Expr list) (k:num). CL_Cached_mkAppRange f A k (LENGTH A) = CL_Expr_mkAppN f (DROP k A)
Proof
  simp [CL_Cached_mkAppRange_eq]
QED

(* Lean: ConLeche.Cached.toList_drop_of_lt  Verify_Cached_DiscC4.lean:263 *)
Theorem CL_Cached_toList_drop_of_lt:
  !(A:CL_Expr list) (i:num). i < LENGTH A ==> DROP i A = EL i A :: DROP (i + 1) A
Proof
  rpt gen_tac >> REWRITE_TAC [GSYM ADD1] >> MATCH_ACCEPT_TAC DROP_BY_DROP_SUC
QED

(* Lean: ConLeche.Cached.toList_drop_of_ge  Verify_Cached_DiscC4.lean:268 *)
Theorem CL_Cached_toList_drop_of_ge:
  !(A:CL_Expr list) (i:num). ~(i < LENGTH A) ==> DROP i A = []
Proof
  simp [NOT_LESS]
QED
