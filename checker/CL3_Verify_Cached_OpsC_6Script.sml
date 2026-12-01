Theory CL3_Verify_Cached_OpsC_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Kernel_ExprOps_1
  CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2
  CL3_Verify_Cached_Erase_3 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3
  CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.instantiateListC_spec  Verify_Cached_OpsC.lean:425 *)
Theorem CL_Expr_instantiateListC_spec:
  !(e:CL_Expr) (vs:CL_Expr list) (d:num). CL_Expr_instantiateListC e vs d = CL_Expr_instantiateList e vs d
Proof
  Cases_on `vs` >-
    simp [CL_Expr_instantiateListC_def, CL_Expr_instantiateList_nil] >>
  simp [CL_Expr_instantiateListC_def, LET_THM] >>
  rpt gen_tac >> IF_CASES_TAC >-
    metis_tac [CL_Expr_bvarB_le, CL_Expr_instantiateList_eq_self] >>
  simp [CL_Expr_instantiateListP_spec, TAKE_LENGTH_ID]
QED

(* Lean: ConLeche.Expr.instSpineChainC_spec  Verify_Cached_OpsC.lean:452 *)
Theorem CL_Expr_instSpineChainC_spec:
  !(args:CL_Expr list) (t:num) (e:CL_Expr). CL_Expr_instSpineChainC args t e = CL_Expr_instSpine args t e
Proof
  Induct >> simp [CL_Expr_instSpineChainC_def, CL_Expr_instSpine_def,
                  CL_Expr_instantiate1C_spec]
QED
