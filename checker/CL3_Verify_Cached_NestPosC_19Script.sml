Theory CL3_Verify_Cached_NestPosC_19
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT_Kernel_Expr CL_Kernel_ExprOps_1 CL_Verify_Denote_IndFrame_1 CLT_Verify_Shift
  CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2 CL3_Verify_Cached_NestPosC_3
  CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5 CL3_Verify_Cached_NestPosC_6
  CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8 CL3_Verify_Cached_NestPosC_9
  CL3_Verify_Cached_NestPosC_10 CL3_Verify_Cached_NestPosC_11 CL3_Verify_Cached_NestPosC_12
  CL3_Verify_Cached_NestPosC_13 CL3_Verify_Cached_NestPosC_14 CL3_Verify_Cached_NestPosC_15
  CL3_Verify_Cached_NestPosC_16 CL3_Verify_Cached_NestPosC_17 CL3_Verify_Cached_NestPosC_18
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.fvsWS_openPis  Verify_Cached_NestPosC.lean:583 *)
Theorem CL_Cached_fvsWS_openPis:
  !(n:num) (d:num) (e:CL_Expr) (fvs:CL_Expr list) (body:CL_Expr).
    CL_openPisAtFvars n e d = SOME (fvs, body) ==> CL_Expr_WScoped d e ==> CL_Cached_FvsWS d fvs
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  rw [CL_Cached_FvsWS_def] >>
  `MEM x fvs` by metis_tac [oEL_EQ_EL, MEM_EL] >>
  `CL_Expr_WScoped (d + n) x` by metis_tac [CL_openPisAtFvars_WScoped] >>
  `?ty. x = CL_Expr_fvar (d + i) ty` by metis_tac [CL_openPisAtFvars_index] >>
  gvs [CL_Expr_WScoped_def, CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def]
QED
