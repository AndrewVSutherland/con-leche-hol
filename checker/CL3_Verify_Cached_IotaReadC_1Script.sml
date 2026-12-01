Theory CL3_Verify_Cached_IotaReadC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_IotaRead CLT_Kernel_Expr CLT3_Cached_ExprOpsC CLT3_Kernel_Inductives_IotaEq
  CLT_Kernel_Level CLT_Kernel_ExprOps CLT3_Kernel_ExprOps CLT3_Cached_IotaReadC CLT_Kernel_Env CLT_Kernel_Name
  CLT3_Cached_CheckerC CLT_Kernel_Inductives_IotaEq CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_Name
  CLT3_Kernel_Inductives_BlockShape CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3
  CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7
  CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11
  CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15
  CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19
  CL3_Verify_Cached_OpsC_20 CL3_Kernel_Inductives_IotaRead_1 CL3_Verify_Cached_WalkersC_1 CL3_Kernel_Install_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.iotaPartsAtC_eq  Verify_Cached_IotaReadC.lean:17 *)
Theorem CL_Cached_iotaPartsAtC_eq:
  !(cvj:CL_ConstantVal) (cnP:num) (mI:num) (rP:num) (rl:CL_RecRule).
    CL_Cached_iotaPartsAtC cvj cnP mI rP rl = CL_iotaPartsAt cvj cnP mI rP rl
Proof
  simp [CL_Cached_iotaPartsAtC_def, CL_iotaPartsAt_def, CL_Expr_instantiateLiftC_spec, CL_Expr_instLevelParams_spec]
QED

(* Lean: ConLeche.Cached.iotaPartsOfC_eq  Verify_Cached_IotaReadC.lean:21 *)
Theorem CL_Cached_iotaPartsOfC_eq:
  !(cv:CL_ConstantVal) (mI:num) (rP:num) (i:num) (rl:CL_RecRule).
    CL_Cached_iotaPartsOfC cv mI rP i rl = CL_iotaPartsOf cv mI rP i rl
Proof
  simp [CL_Cached_iotaPartsOfC_def, CL_iotaPartsOf_def, CL_Expr_liftLooseBVarsC_spec, CL_Cached_Expr_dropVarsC_eq]
QED

(* Lean: ConLeche.Cached.paramsAnnEqC_eq  Verify_Cached_IotaReadC.lean:26 *)
Theorem CL_Cached_paramsAnnEqC_eq:
  !(f:CL_Name -> CL_ConstantInfo option) (cvj:CL_ConstantVal) (cnP:num) (cv:CL_ConstantVal) (rl:CL_RecRule).
    CL_Cached_paramsAnnEqC f cvj cnP cv rl <=> CL_paramsAnnEq f cvj cnP cv rl
Proof
  simp [CL_Cached_paramsAnnEqC_def, CL_paramsAnnEq_def, CL_Expr_instLevelParams_spec]
QED

(* Lean: ConLeche.Cached.iotaPartsRelC_eq  Verify_Cached_IotaReadC.lean:31 *)
Theorem CL_Cached_iotaPartsRelC_eq:
  !(f:CL_Name -> CL_ConstantInfo option) (cvj:CL_ConstantVal) (cnP:num) (cv:CL_ConstantVal) (rl:CL_RecRule) (p':CL_IotaParts) (p:CL_IotaParts).
    CL_Cached_iotaPartsRelC f cvj cnP cv rl p' p <=> CL_iotaPartsRel f cvj cnP cv rl p' p
Proof
  simp [CL_Cached_iotaPartsRelC_def, CL_iotaPartsRel_def, CL_Cached_paramsAnnEqC_eq]
QED

(* Lean: ConLeche.Cached.ruleReadsBC_eq  Verify_Cached_IotaReadC.lean:36 *)
Theorem CL_Cached_ruleReadsBC_eq:
  !(f:CL_Name -> CL_ConstantInfo option) (cv:CL_ConstantVal) (mI:num) (rP:num) (i:num) (rl:CL_RecRule).
    CL_Cached_ruleReadsBC f cv mI rP i rl <=> CL_ruleReadsB f cv mI rP i rl
Proof
  simp [CL_Cached_ruleReadsBC_def, CL_ruleReadsB_def, CL_Cached_iotaPartsOfC_eq,
        CL_Cached_iotaPartsAtC_eq, CL_Cached_iotaPartsRelC_eq]
QED

(* Lean: ConLeche.Cached.recReadsOkC_eq  Verify_Cached_IotaReadC.lean:41 *)
Theorem CL_Cached_recReadsOkC_eq:
  !(f:CL_Name -> CL_ConstantInfo option). CL_Cached_recReadsOkC f = CL_recReadsOk f
Proof
  gen_tac >> simp [FUN_EQ_THM] >> gen_tac >> Cases_on `x` >>
  simp [CL_Cached_recReadsOkC_def, CL_recReadsOk_def, CL_Cached_ruleReadsBC_eq]
QED

(* Lean: ConLeche.Cached.blockReadsOkC_eq  Verify_Cached_IotaReadC.lean:46 *)
Theorem CL_Cached_blockReadsOkC_eq:
  !(f:CL_Name -> CL_ConstantInfo option) (p:CL_BlockShape).
    CL_Cached_blockReadsOkC f p = CL_blockReadsOk f p
Proof
  simp [CL_Cached_blockReadsOkC_def, CL_blockReadsOk_def, CL_Cached_recReadsOkC_eq,
        CL_Cached_blockRecsC_eq]
QED
