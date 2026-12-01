Theory CL3_Verify_Cached_OpsC_19
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Cached_ExprNodes
  CLT3_Kernel_Expr CL_Kernel_ExprOps_1 CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Cached_ExprNodes_1
  CL3_Kernel_Expr_1 CL3_Kernel_Expr_2 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2
  CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6
  CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10
  CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14
  CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.instantiateLiftP_spec  Verify_Cached_OpsC.lean:1250 *)
Theorem CL_Expr_instantiateLiftP_spec:
  !(vs:CL_Expr list) (e:CL_Expr) (d:num). CL_Expr_instantiateLiftP vs e d = CL_Expr_instantiateLift e vs d
Proof
  gen_tac >> Induct_on `e` >> rpt gen_tac >>
  simp [Once CL_Expr_instantiateLiftP_def, CL_Expr_bvarB_eq] >>
  TRY IF_CASES_TAC >> simp [CL_Expr_instantiateLift_of_bvarBound_le] >>
  simp [CL_Expr_instantiateLift_def, CL_Expr_mkBvar_eq,
        CL_Expr_liftLooseBVarsP_spec, CL_Expr_mkApp_eq, CL_Expr_mkLam_eq,
        CL_Expr_mkForallE_eq, CL_Expr_mkLetE_eq, CL_Expr_mkProj_eq]
QED
