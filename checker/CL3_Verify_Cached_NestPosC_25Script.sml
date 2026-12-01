Theory CL3_Verify_Cached_NestPosC_25
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CLT_Kernel_Env CLT_Kernel_ExprOps CLT_Verify_Shift CL3_Verify_Shift_1 CL3_Verify_Shift_2
  CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
  CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2 CL3_Verify_Cached_NestPosC_3
  CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5 CL3_Verify_Cached_NestPosC_6
  CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8 CL3_Verify_Cached_NestPosC_9
  CL3_Verify_Cached_NestPosC_10 CL3_Verify_Cached_NestPosC_11 CL3_Verify_Cached_NestPosC_12
  CL3_Verify_Cached_NestPosC_13 CL3_Verify_Cached_NestPosC_14 CL3_Verify_Cached_NestPosC_15
  CL3_Verify_Cached_NestPosC_16 CL3_Verify_Cached_NestPosC_17 CL3_Verify_Cached_NestPosC_18
  CL3_Verify_Cached_NestPosC_19 CL3_Verify_Cached_NestPosC_20 CL3_Verify_Cached_NestPosC_21
  CL3_Verify_Cached_NestPosC_22 CL3_Verify_Cached_NestPosC_23 CL3_Verify_Cached_NestPosC_24
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem fvarsBelow_zero_closed[local]:
  !e. CL_Expr_fvarsBelow 0 e ==> ~CL_Expr_hasFvar e
Proof
  Induct >> simp [CL_Expr_fvarsBelow_def, CL_Expr_hasFvar_def] >> metis_tac []
QED

(* Lean: ConLeche.Cached.ctorsClosed  Verify_Cached_NestPosC.lean:718 *)
Theorem CL_Cached_ctorsClosed:
  !(memberCtors:(CL_ConstantVal # num) list list).
    (!(ctorList:(CL_ConstantVal # num) list).
       MEM ctorList memberCtors ==>
       (!(c:CL_ConstantVal # num). MEM c ctorList ==> CL_Expr_WScoped 0 (FST c).type)) ==>
    CL_Cached_ListAll (CL_Cached_ListAll CL_Cached_CtorClosed) memberCtors
Proof
  rw [CL_Cached_ListAll_def, CL_Cached_CtorClosed_def] >>
  metis_tac [CL_Expr_WScoped_fvarsBelow, fvarsBelow_zero_closed]
QED
