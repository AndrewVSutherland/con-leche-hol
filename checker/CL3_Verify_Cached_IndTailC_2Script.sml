Theory CL3_Verify_Cached_IndTailC_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_IndTail CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_FEnv CLT_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT3_Cached_ExprOpsC CLT3_Cached_StateC CLT_Kernel_Level CL3_Kernel_DeclCheck_1
  CL3_Kernel_Inductives_StructInstall_1 CL3_Verify_EnvBound_1 CL3_Verify_CheckerF_1 CL3_Verify_CheckerF_2
  CL3_Verify_CheckerF_3 CL3_Verify_Cached_GuardsC_1 CL3_Verify_Cached_GuardsC_2 CL3_Verify_Cached_GuardsC_3
  CL3_Verify_Cached_GuardsC_4 CL3_Verify_Cached_GuardsC_5 CL3_Kernel_Inductives_BlockTail_1
  CL3_Verify_Cached_IndTailC_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.checkStructProjTableC_eq  Verify_Cached_IndTailC.lean:131 *)
Theorem CL_Cached_checkStructProjTableC_eq:
  !(t:CL_ProjTable) (env:CL_Env).
    CL_Cached_checkStructProjTableC t (CL_mkFEnv env) = CL_checkStructProjTable_CheckCM t env
Proof
  simp [CL_Cached_checkStructProjTableC_def, CL_checkStructProjTable_CheckCM_def,
        CL_Expr_allLevelParamsDefinedC_spec, CL_Cached_constsResolveFC_spec,
        CL_FEnv_ok_mkFEnv, CL_constsResolveF_eq, CL_mkFEnv_findQ,
        CL_mkFEnv_findTableQ]
QED

(* Lean: ConLeche.Cached.checkBlockTablesC_eq  Verify_Cached_IndTailC.lean:136 *)
Theorem CL_Cached_checkBlockTablesC_eq:
  !(env:CL_Env) (Q:CL_ProjTable list).
    CL_Cached_checkBlockTablesC (CL_mkFEnv env) Q = CL_checkBlockTables_CheckCM env Q
Proof
  gen_tac >> Induct_on `Q` >>
  simp [CL_Cached_checkBlockTablesC_def, CL_checkBlockTables_CheckCM_def,
        CL_Cached_checkStructProjTableC_eq]
QED
