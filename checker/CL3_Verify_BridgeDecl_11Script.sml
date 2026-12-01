Theory CL3_Verify_BridgeDecl_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_CheckerBase_1 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2
  CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6
  CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.checkBlockPositivity_datF  Verify_BridgeDecl.lean:885 *)
Theorem CL_checkBlockPositivity_datF:
  !(mode:CL_CheckMode) (env1:CL_Env) (findQ:CL_Name -> CL_ConstantInfo option) (p:CL_BlockShape) (FF:num).
    CL_checkBlockPositivity_FueledM (CL_fueledOpsM mode) env1 findQ p FF =
      CL_checkBlockPositivity_CheckM (CL_fueledOps mode FF) env1 findQ p
Proof
  rpt gen_tac >>
  simp [CL_checkBlockPositivity_FueledM_def, CL_checkBlockPositivity_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def,
        CL_blockNestCtx_datF, CL_nestUniform_datF, CL_nestRoot_datF,
        CL_checkAbsCtorSortsAll_datF] >>
  AP_TERM_TAC >> simp [FUN_EQ_THM, FORALL_PROD] >> rpt gen_tac >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> rpt gen_tac >>
  AP_TERM_TAC >> simp [FUN_EQ_THM, FORALL_PROD]
QED
