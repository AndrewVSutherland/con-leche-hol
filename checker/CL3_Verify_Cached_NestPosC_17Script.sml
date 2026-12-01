Theory CL3_Verify_Cached_NestPosC_17
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CL_Kernel_ExprOps_1 CLT_Verify_Shift CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2
  CL3_Verify_Cached_NestPosC_3 CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5
  CL3_Verify_Cached_NestPosC_6 CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8
  CL3_Verify_Cached_NestPosC_9 CL3_Verify_Cached_NestPosC_10 CL3_Verify_Cached_NestPosC_11
  CL3_Verify_Cached_NestPosC_12 CL3_Verify_Cached_NestPosC_13 CL3_Verify_Cached_NestPosC_14
  CL3_Verify_Cached_NestPosC_15 CL3_Verify_Cached_NestPosC_16
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.FvsWS  Verify_Cached_NestPosC.lean:548 *)
Definition CL_Cached_FvsWS_def:
  (CL_Cached_FvsWS : num -> CL_Expr list -> bool) (nP:num) (fvs:CL_Expr list) <=>
    !(i:num) (x:CL_Expr). oEL i fvs = SOME x ==> CL_Expr_WScoped (nP + i) (CL_Expr_fvarTypeD x)
End

(* Lean: ConLeche.Cached.FvsWS.get  Verify_Cached_NestPosC.lean:553 *)
Theorem CL_Cached_FvsWS_get:
  !(nP:num) (fvs:CL_Expr list).
    CL_Cached_FvsWS nP fvs ==>
    (!(j:num) (x:CL_Expr). oEL j fvs = SOME x ==> CL_Expr_WScoped (nP + j) (CL_Expr_fvarTypeD x))
Proof
  simp [CL_Cached_FvsWS_def]
QED
