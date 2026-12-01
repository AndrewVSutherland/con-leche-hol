Theory CL3_Verify_Cached_NestPosC_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_ExprOps CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2
  CL3_Verify_Cached_Erase_3 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3
  CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7
  CL3_Verify_Cached_Grind_8 CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2
  CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2 CL3_Verify_Cached_NestPosC_3
  CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5 CL3_Verify_Cached_NestPosC_6
  CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8 CL3_Verify_Cached_NestPosC_9
  CL3_Verify_Cached_NestPosC_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.allWS_nestWalkStack  Verify_Cached_NestPosC.lean:422 *)
Theorem CL_Cached_allWS_nestWalkStack:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list) (ds:CL_Expr list).
    CL_Cached_AllWS (CL_NestCtx_hiAt ctx (LENGTH prog)) ds ==>
    CL_Cached_AllWS (CL_NestCtx_hiAt ctx (LENGTH (CL_nestWalkStack ctx prog ds))) ds
Proof
  rpt gen_tac >>
  simp [CL_nestWalkStack_def] >>
  IF_CASES_TAC >>
  fs [CL_Cached_AllWS_def, EVERY_MEM] >>
  metis_tac [CL_WScoped_of_fvarsBelow, CL_Expr_fvarB_le]
QED
