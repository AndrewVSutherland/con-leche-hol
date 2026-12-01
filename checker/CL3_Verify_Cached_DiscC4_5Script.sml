Theory CL3_Verify_Cached_DiscC4_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Verify_Shift CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_DiscC4_1 CL3_Verify_Cached_DiscC4_2
  CL3_Verify_Cached_DiscC4_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.allWS_getAppArgs_app  Verify_Cached_DiscC4.lean:288 *)
Theorem CL_Cached_allWS_getAppArgs_app:
  !(d:num) (v:CL_Expr) (a:CL_Expr).
    CL_Expr_WScoped d v ==> CL_Expr_WScoped d a ==> CL_Cached_AllWS d (CL_Expr_getAppArgs (CL_Expr_app v a))
Proof
  rpt strip_tac >>
  irule CL_Cached_allWS_getAppArgs >>
  simp [CL_Cached_wscoped_app_eq]
QED

(* Lean: ConLeche.Cached.AllWS.getElem  Verify_Cached_DiscC4.lean:294 *)
Theorem CL_Cached_AllWS_getElem:
  !(d:num) (A:CL_Expr list). CL_Cached_AllWS d A ==> (!(i:num). i < LENGTH A ==> CL_Expr_WScoped d (EL i A))
Proof
  rw [CL_Cached_AllWS_def] >>
  metis_tac [EL_MEM]
QED
