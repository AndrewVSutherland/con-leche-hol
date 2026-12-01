Theory CL3_Verify_BridgeDecl_17
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_Name CLT_Kernel_CoreDefs
  CLT3_Kernel_Env CLT_Kernel_ExprOps CLT3_Kernel_CheckerBase CLT_Kernel_Level CLT3_Kernel_Core
  CLT3_Kernel_Checker CLT3_Kernel_CoreDefs CLT3_Kernel_NatOpPinSet CLT3_Kernel_TrustAxioms CLT3_Kernel_Basis
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Kernel_Checker_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_TrustAxioms_1 CL3_Verify_BridgeDecl_1
  CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5
  CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9
  CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13
  CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem bridge_ops_atF[local]:
  ((CL_fueledOpsM mode).inferType env d e FF = (CL_fueledOps mode FF).inferType env d e) /\
  ((CL_fueledOpsM mode).ensureSort env d e FF = (CL_fueledOps mode FF).ensureSort env d e) /\
  ((CL_fueledOpsM mode).isDefEq env d a b FF = (CL_fueledOps mode FF).isDefEq env d a b)
Proof
  simp [CL_fueledOpsM_def, CL_fueledOps_def]
QED

Theorem bridge_liftFueled_atF[local]:
  CL_liftFueled_FueledM what oo FF = CL_liftFueled_CheckM what oo
Proof
  Cases_on `oo` >>
  simp [CL_liftFueled_FueledM_def, CL_liftFueled_CheckM_def,
        CL_FueledM_pure_def, CL_FueledM_throw_def]
QED

(* Lean: ConLeche.checkDefnVal_datF  Verify_BridgeDecl.lean:1039 *)
Theorem CL_checkDefnVal_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (cv:CL_ConstantVal) (value:CL_Expr) (hint:CL_ReducibilityHint) (FF:num).
    CL_checkDefnVal_FueledM (CL_fueledOpsM mode) env cv value hint FF =
      CL_checkDefnVal_CheckM (CL_fueledOps mode FF) env cv value hint
Proof
simp [CL_checkDefnVal_FueledM_def, CL_checkDefnVal_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
        COND_RATOR, bridge_ops_atF, bridge_liftFueled_atF]
QED

(* Lean: ConLeche.checkThmVal_datF  Verify_BridgeDecl.lean:1046 *)
Theorem CL_checkThmVal_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (cv:CL_ConstantVal) (value:CL_Expr) (FF:num).
    CL_checkThmVal_FueledM (CL_fueledOpsM mode) env cv value FF =
      CL_checkThmVal_CheckM (CL_fueledOps mode FF) env cv value
Proof
simp [CL_checkThmVal_FueledM_def, CL_checkThmVal_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
        COND_RATOR, bridge_ops_atF, bridge_liftFueled_atF]
QED

(* Lean: ConLeche.checkOpaqueVal_datF  Verify_BridgeDecl.lean:1053 *)
Theorem CL_checkOpaqueVal_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (cv:CL_ConstantVal) (value:CL_Expr) (FF:num).
    CL_checkOpaqueVal_FueledM (CL_fueledOpsM mode) env cv value FF =
      CL_checkOpaqueVal_CheckM (CL_fueledOps mode FF) env cv value
Proof
simp [CL_checkOpaqueVal_FueledM_def, CL_checkOpaqueVal_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
        COND_RATOR, bridge_ops_atF]
QED

(* Lean: ConLeche.certifyNatEqs_datF  Verify_BridgeDecl.lean:1060 *)
Theorem CL_certifyNatEqs_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (FF:num) (eqs:(CL_Expr # CL_Expr) list).
    CL_certifyNatEqs_FueledM (CL_fueledOpsM mode) env eqs FF =
      CL_certifyNatEqs_CheckM (CL_fueledOps mode FF) env eqs
Proof
rpt gen_tac >> Induct_on `eqs` >>
  simp [CL_certifyNatEqs_FueledM_def, CL_certifyNatEqs_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, COND_RATOR,
        bridge_ops_atF]
QED

(* Lean: ConLeche.checkDivModCerts_datF  Verify_BridgeDecl.lean:1081 *)
Theorem CL_checkDivModCerts_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (c:CL_Name) (annVal:CL_Expr) (FF:num) (stmts:(CL_Expr list # CL_Expr) list) (proofs:CL_Expr list).
    CL_checkDivModCerts_FueledM (CL_fueledOpsM mode) env c annVal stmts proofs FF =
      CL_checkDivModCerts_CheckM (CL_fueledOps mode FF) env c annVal stmts proofs
Proof
rpt gen_tac >> qid_spec_tac `proofs` >> Induct_on `stmts` >>
  gen_tac >> Cases_on `proofs` >>
  TRY (rename1 `CL_checkDivModCerts_FueledM _ _ _ _ (row::_) _ _ = _` >> PairCases_on `row`) >>
  simp [CL_checkDivModCerts_FueledM_def, CL_checkDivModCerts_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, COND_RATOR,
        bridge_ops_atF]
QED

(* Lean: ConLeche.checkTypePins_datF  Verify_BridgeDecl.lean:1103 *)
Theorem CL_checkTypePins_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (FF:num) (tps:(CL_Name # CL_Expr) list).
    CL_checkTypePins_FueledM (CL_fueledOpsM mode) env tps FF =
      CL_checkTypePins_CheckM (CL_fueledOps mode FF) env tps
Proof
rpt gen_tac >> Induct_on `tps` >>
  simp [CL_checkTypePins_FueledM_def, CL_checkTypePins_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, COND_RATOR,
        bridge_ops_atF]
QED

(* Lean: ConLeche.checkDivModPinAt_datF  Verify_BridgeDecl.lean:1117 *)
Theorem CL_checkDivModPinAt_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (c:CL_Name) (value':CL_Expr) (ps:CL_NatOpPinSet) (FF:num).
    CL_checkDivModPinAt_FueledM (CL_fueledOpsM mode) env c value' ps FF =
      CL_checkDivModPinAt_CheckM (CL_fueledOps mode FF) env c value' ps
Proof
simp [CL_checkDivModPinAt_FueledM_def, CL_checkDivModPinAt_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, COND_RATOR,
        CL_checkTypePins_datF, CL_checkDivModCerts_datF, bridge_ops_atF]
QED

(* Lean: ConLeche.checkDivModPinLoop_datF  Verify_BridgeDecl.lean:1130 *)
Theorem CL_checkDivModPinLoop_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (c:CL_Name) (value':CL_Expr) (FF:num) (pss:CL_NatOpPinSet list) (tried:CL_String list).
    CL_checkDivModPinLoop_FueledM (CL_fueledOpsM mode) env c value' pss tried FF =
      CL_checkDivModPinLoop_CheckM (CL_fueledOps mode FF) env c value' pss tried
Proof
rpt gen_tac >> qid_spec_tac `tried` >> Induct_on `pss` >>
  simp [CL_checkDivModPinLoop_FueledM_def, CL_checkDivModPinLoop_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
        COND_RATOR, CL_checkDivModPinAt_datF]
QED

(* Lean: ConLeche.checkDivModPin_datF  Verify_BridgeDecl.lean:1147 *)
Theorem CL_checkDivModPin_datF:
  !(mode:CL_CheckMode) (pins:CL_NatOpPinSet list) (env:CL_Env) (env2:CL_Env) (c:CL_Name) (FF:num).
    CL_checkDivModPin_FueledM (CL_fueledOpsM mode) pins env env2 c FF =
      CL_checkDivModPin_CheckM (CL_fueledOps mode FF) pins env env2 c
Proof
rpt gen_tac >>
  Cases_on `CL_Env_findQ env2 c` >>
  TRY (rename1 `CL_Env_findQ env2 c = SOME ci` >> Cases_on `ci`) >>
  simp [CL_checkDivModPin_FueledM_def, CL_checkDivModPin_CheckM_def,
        CL_FueledM_throw_def, COND_RATOR, CL_checkDivModPinLoop_datF]
QED

(* Lean: ConLeche.checkReducePin_datF  Verify_BridgeDecl.lean:1158 *)
Theorem CL_checkReducePin_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (env2:CL_Env) (c:CL_Name) (value:CL_Expr) (FF:num).
    CL_checkReducePin_FueledM (CL_fueledOpsM mode) env env2 c value FF =
      CL_checkReducePin_CheckM (CL_fueledOps mode FF) env env2 c value
Proof
simp [CL_checkReducePin_FueledM_def, CL_checkReducePin_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
        COND_RATOR, bridge_ops_atF]
QED

(* Lean: ConLeche.checkQuotRecord_datF  Verify_BridgeDecl.lean:1169 *)
Theorem CL_checkQuotRecord_datF:
  !(env:CL_Env) (k:CL_QuotKind) (cv:CL_ConstantVal) (FF:num).
    CL_checkQuotRecord_FueledM env k cv FF = CL_checkQuotRecord_CheckM env k cv
Proof
simp [CL_checkQuotRecord_FueledM_def, CL_checkQuotRecord_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_throw_def, COND_RATOR,
        CL_Except_bind_simps, CL_FueledM_pure_def,
        CL_installBasisDecl_FueledM_def, CL_installBasisDecl_CheckM_def]
QED
