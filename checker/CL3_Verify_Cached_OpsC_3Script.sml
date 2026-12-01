Theory CL3_Verify_Cached_OpsC_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Cached_ExprNodes
  CLT3_Kernel_Expr CL_Kernel_ExprOps_1 CL3_Cached_ExprNodes_1 CL3_Verify_Cached_Erase_1
  CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3 CL3_Kernel_Expr_1 CL3_Kernel_Expr_2
  CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.instantiate1P_spec  Verify_Cached_OpsC.lean:105 *)
Theorem CL_Expr_instantiate1P_spec:
  !(v:CL_Expr) (e:CL_Expr) (d:num). CL_Expr_instantiate1P v e d = CL_Expr_instantiate1 e v d
Proof
  gen_tac >> Induct >> rpt gen_tac >>
  simp [Once CL_Expr_instantiate1P_def] >> TRY IF_CASES_TAC >>
  TRY (CONV_TAC SYM_CONV >> irule CL_Expr_instantiate1_eq_self >>
       irule CL_Expr_bvarB_le >> first_assum ACCEPT_TAC) >>
  simp [CL_Expr_mkBvar_eq, CL_Expr_mkApp_eq, CL_Expr_mkLam_eq,
        CL_Expr_mkForallE_eq, CL_Expr_mkLetE_eq, CL_Expr_mkProj_eq,
        CL_Expr_instantiate1_def]
QED
