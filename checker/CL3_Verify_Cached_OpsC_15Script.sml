Theory CL3_Verify_Cached_OpsC_15
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Kernel_ExprOps_1
  CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2
  CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6
  CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10
  CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem piResidualAcc_eq[local]:
  !acc e ass. CL_Expr_piResidualAcc acc e ass =
    CL_piResidual (CL_Expr_instantiateList e acc 0) ass
Proof
  ho_match_mp_tac CL_Expr_piResidualAcc_ind >> conj_tac
  >- simp [Once CL_Expr_piResidualAcc_def, CL_piResidual_def,
           CL_Expr_instantiateListC_spec] >>
  rpt gen_tac >> strip_tac >> Cases_on ‘e’ >>
  simp [Once CL_Expr_piResidualAcc_def, CL_piResidual_def,
        CL_Expr_instList_app, CL_Expr_instList_lam, CL_Expr_instList_forallE,
        CL_Expr_instList_letE, CL_Expr_instList_proj,
        GSYM CL_Expr_instList_leaf, CL_Expr_looseBVarsBounded_def]
  >- (Cases_on ‘acc’ >>
      gvs [CL_Expr_instantiateList_nil, CL_piResidual_def,
           CL_Expr_instantiateListC_spec]) >>
  gvs [CL_Expr_instantiateList_cons]
QED

(* Lean: ConLeche.Expr.piResidualAcc_spec  Verify_Cached_OpsC.lean:1052 *)
Theorem CL_Expr_piResidualAcc_spec:
  !(ass:CL_Expr list) (acc:CL_Expr list) (e:CL_Expr).
    CL_Expr_OptEr (CL_Expr_piResidualAcc acc e ass) (CL_piResidual (CL_Expr_instantiateList e acc 0) ass)
Proof
  simp [piResidualAcc_eq] >> rpt gen_tac >>
  Cases_on ‘CL_piResidual (CL_Expr_instantiateList e acc 0) ass’ >>
  simp [CL_Expr_OptEr_def]
QED
