Theory CL3_Verify_BridgeDecl_15
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_Name CLT_Kernel_Name CLT3_Kernel_CoreDefs CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_BlockTail CLT3_Kernel_Env CLT_Kernel_Env CLT3_Kernel_CheckerBase CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_BlockTail_1 CL3_Kernel_CheckerBase_1
  CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4
  CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8
  CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12
  CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.reduceMember_datF  Verify_BridgeDecl.lean:1012 *)
Theorem CL_reduceMember_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (nP:num) (ms:CL_MemberShape) (FF:num).
    CL_reduceMember_FueledM (CL_fueledOpsM mode) env ms nP FF =
      CL_reduceMember_CheckM (CL_fueledOps mode FF) env ms nP
Proof
  rpt gen_tac >>
  Cases_on `CL_formerDefHeaded ms.cvT` >>
  Cases_on `MEM ms.cvT.name CL_declinedAtDefinition` >>
  simp [CL_reduceMember_FueledM_def, CL_reduceMember_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
        CL_checkConstantVal_datF, CL_reducedFormer_datF,
        CL_fueledOpsM_isDefEq_atF] >>
  AP_TERM_TAC >> ABS_TAC >> AP_TERM_TAC >> ABS_TAC >>
  AP_TERM_TAC >> ABS_TAC >> Cases_on `r` >>
  simp [CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def]
QED

(* Lean: ConLeche.reduceMembers_datF  Verify_BridgeDecl.lean:1021 *)
Theorem CL_reduceMembers_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (nP:num) (FF:num) (l:CL_MemberShape list).
    CL_reduceMembers_FueledM (CL_fueledOpsM mode) env nP l FF =
      CL_reduceMembers_CheckM (CL_fueledOps mode FF) env nP l
Proof
  rpt gen_tac >> Induct_on `l` >>
  simp [CL_reduceMembers_FueledM_def, CL_reduceMembers_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_reduceMember_datF]
QED
