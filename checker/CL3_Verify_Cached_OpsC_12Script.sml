Theory CL3_Verify_Cached_OpsC_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Cached_ExprNodes
  CLT3_Kernel_Expr CL3_Verify_AbstractRange_1 CL3_Cached_ExprNodes_1 CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2
  CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3 CL3_Kernel_Expr_1
  CL3_Kernel_Expr_2 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3
  CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7
  CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.abstractRangeP_spec  Verify_Cached_OpsC.lean:731 *)
Theorem CL_Expr_abstractRangeP_spec:
  !(d:num) (k:num) (e:CL_Expr) (c:num). CL_Expr_abstractRangeP d k e c = CL_Expr_abstractRange e d k c
Proof
  gen_tac >> gen_tac >> Induct_on `e` >> rpt strip_tac >>
  ONCE_REWRITE_TAC [CL_Expr_abstractRangeP_def] >>
  (IF_CASES_TAC >- metis_tac [CL_Expr_fvarB_le, CL_abstractRange_eq_self]) >>
  simp [CL_Expr_abstractRange_def, CL_Expr_mkBvar_eq, CL_Expr_mkApp_eq,
        CL_Expr_mkLam_eq, CL_Expr_mkForallE_eq, CL_Expr_mkLetE_eq,
        CL_Expr_mkProj_eq]
QED
