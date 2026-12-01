Theory CL3_Verify_Cached_DiscC4_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CLT_Kernel_Expr CLT_Kernel_ExprOps CL_Kernel_ExprOps_1 CLT_Verify_Shift
  CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4
  CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8
  CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12
  CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16
  CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18 CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20
  CL3_Verify_BetaSpine_21 CL3_Verify_BetaSpine_22 CL3_Verify_BetaSpine_23 CL3_Verify_BetaSpine_24
  CL3_Verify_BetaSpine_25 CL3_Verify_BetaSpine_26 CL3_Verify_BetaSpine_27 CL3_Verify_BetaSpine_28
  CL3_Verify_BetaSpine_29 CL3_Verify_BetaSpine_30 CL3_Verify_BetaSpine_31 CL3_Verify_BetaSpine_32
  CL3_Verify_BetaSpine_33 CL3_Verify_Cached_DiscC4_1 CL3_Verify_Cached_DiscC4_2 CL3_Verify_Cached_DiscC4_3
  CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.wscoped_peel  Verify_Cached_DiscC4.lean:323 *)
Theorem CL_Cached_wscoped_peel:
  !(d:num) (ty:CL_Expr) (body:CL_Expr) (a:CL_Expr) (acc:CL_Expr list).
    CL_Expr_WScoped d (CL_Expr_instantiateList (CL_Expr_lam ty body) acc 0) ==>
    CL_Expr_WScoped d a ==>
    CL_Expr_WScoped d (CL_Expr_instantiateList body (a :: acc) 0)
Proof
  simp [CL_Expr_instantiateList_cons, CL_Expr_instantiateList_def,
        CL_Expr_WScoped_def] >>
  metis_tac [CL_Expr_WScoped_instantiate1_gen]
QED
