Theory CL3_Verify_Cached_DiscC2_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Cached_CoreC CLT3_Cached_ExprOpsC CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_FEnv
  CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_PropRead CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2
  CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6
  CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10
  CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14
  CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18
  CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20 CL3_Verify_EnvBound_1 CL3_Verify_Cached_DiscC2_1
  CL3_Verify_Cached_DiscC2_2 CL3_Verify_Cached_DiscC2_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.unitLikeShapeF_mkFEnv  Verify_Cached_DiscC2.lean:121 *)
Theorem CL_Cached_unitLikeShapeF_mkFEnv:
  !(env:CL_Env) (w:CL_Expr). CL_Cached_unitLikeShapeF (CL_mkFEnv env) w = CL_unitLikeShape env w
Proof
  simp [CL_Cached_unitLikeShapeF_def, CL_unitLikeShape_def, CL_unitFieldTele_def,
        CL_mkFEnv_findQ, CL_mkFEnv_findTableQ, CL_Expr_getAppArgsC_spec,
        CL_Expr_instLevelParams_spec, CL_Expr_instantiateRev_spec,
        OPTION_MAP_COMPOSE, o_DEF]
QED
