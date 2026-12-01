Theory CL3_Semantics_Bridge_DeclRun_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Level CLT_Kernel_Name CLT3_Kernel_TrustAxioms CLT3_Kernel_NatOpPinSet
  CLT3_Kernel_Checker CLT3_Kernel_CoreDefs CLT3_Kernel_Name CLT3_Kernel_Core CLT3_Kernel_Basis_Names
  CLT3_Kernel_StdAxioms CLT_Kernel_Basis_Names CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Kernel_TypeChecker_1 CL3_Verify_Extend_Inversions_1 CL3_Semantics_DeclRun_1 CL3_Kernel_CheckerBase_1
  CL3_Kernel_TrustAxioms_1 CL3_Kernel_Checker_1 CL3_Verify_ReducePinInv_1 CL3_Verify_DivModInv_1
  CL3_Kernel_CheckDecl_1 CL3_Semantics_Bridge_Decl_1 CL3_Kernel_StdAxioms_1 CL3_Semantics_Decl_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.constantValRun_of  Semantics_Bridge_DeclRun.lean:39 *)
Theorem CL_Semantics_constantValRun_of:
  !(env:CL_Env) (FF:num) (cv:CL_ConstantVal) (a:bool) (b:bool) (c:bool).
    CL_checkConstantVal_CheckM (CL_fueledOps CL_CheckMode_verified FF) env cv a b c = CL_Except_ok () ==>
    ~CL_Expr_hasFvar cv.type /\
    CL_Expr_looseBVarsBounded 0 cv.type /\
    CL_Semantics_ConstantValRun FF env cv cv.type
Proof
  rpt gen_tac >> disch_tac >>
  drule CL_checkConstantVal_inv >> strip_tac >>
  drule CL_checkConstantVal_litShapeAt >> strip_tac >>
  simp [CL_Semantics_ConstantValRun_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.valueFrontRun_of  Semantics_Bridge_DeclRun.lean:53 *)
Theorem CL_Semantics_valueFrontRun_of:
  !(env:CL_Env) (FF:num) (cv:CL_ConstantVal) (value:CL_Expr) (type':CL_Expr) (value':CL_Expr) (vtype:CL_Expr).
    CL_Expr_looseBVarsBounded 0 value ==>
    ~CL_Expr_hasFvar value ==>
    value' = value ==>
    CL_Expr_allLevelParamsDefined cv.levelParams value' ==>
    CL_Expr_constsResolve env value' ==>
    CL_inferTypeCore CL_CheckMode_verified F env FF 0 value' = CL_Except_ok vtype ==>
    CL_isDefEqCore CL_CheckMode_verified F env FF 0 vtype type' = CL_Except_ok T ==>
    CL_Semantics_ValueFrontRun FF env cv value type' value'
Proof
  rw [CL_Semantics_ValueFrontRun_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.reducePinRun_of  Semantics_Bridge_DeclRun.lean:70 *)
Theorem CL_Semantics_reducePinRun_of:
  !(env:CL_Env) (env':CL_Env) (FF:num) (c:CL_Name) (value:CL_Expr).
    CL_checkReducePin_CheckM (CL_fueledOps CL_CheckMode_verified FF) env env' c value = CL_Except_ok () ==>
    CL_Semantics_ReducePinRun FF env env' c value
Proof
  rpt gen_tac >> disch_tac >> drule CL_Verify_checkReducePin_inv >>
  simp [CL_Semantics_ReducePinRun_def]
QED

(* Lean: ConLeche.Semantics.divModPinRun_of  Semantics_Bridge_DeclRun.lean:81 *)
Theorem CL_Semantics_divModPinRun_of:
  !(pins:CL_NatOpPinSet list) (env:CL_Env) (env':CL_Env) (FF:num) (c:CL_Name) (cv0:CL_ConstantVal) (v:CL_Expr) (hint0:CL_ReducibilityHint).
    CL_Env_findQ env' c = SOME (CL_ConstantInfo_defnInfo cv0 v hint0) ==>
    CL_checkDivModPin_CheckM (CL_fueledOps CL_CheckMode_verified FF) pins env env' c = CL_Except_ok () ==>
    CL_Semantics_DivModPinRun FF env env' c v
Proof
  rpt gen_tac >> rpt disch_tac >> drule CL_checkDivModPin_inv >>
  simp [CL_Semantics_DivModPinRun_def] >> metis_tac []
QED

Theorem liftFueled_ok_local:
  CL_liftFueled_CheckM what result = CL_Except_ok a <=> result = SOME a
Proof
  Cases_on `result` >> simp [CL_liftFueled_CheckM_def]
QED

(* Lean: ConLeche.Semantics.declThmRun_of  Semantics_Bridge_DeclRun.lean:102 *)
Theorem CL_Semantics_declThmRun_of:
  !(pins:CL_NatOpPinSet list) (env:CL_Env) (env2:CL_Env) (FF:num) (cv:CL_ConstantVal) (value:CL_Expr).
    CL_checkDeclKind_CheckM (CL_fueledOps CL_CheckMode_verified FF) pins env
      (CL_Declaration_thmDecl cv value) =
      CL_Except_ok env2 ==>
    CL_Semantics_DeclThmRun FF env cv value env2
Proof
  rpt gen_tac >>
  simp [CL_checkDeclKind_CheckM_def, Once CL_Except_bind_ok] >>
  strip_tac >>
  drule CL_Semantics_constantValRun_of >> strip_tac >>
  drule CL_checkConstantVal_opName_false >> strip_tac >>
  qpat_x_assum `CL_checkThmVal_CheckM _ _ _ _ = _` mp_tac >>
  simp [CL_checkThmVal_CheckM_def, CL_fueledOps_def, CL_Except_bind_ok,
        CL_Except_bind_simps, liftFueled_ok_local, AllCaseEqs()] >>
  strip_tac >> gvs [] >>
  rw [CL_Semantics_DeclThmRun_def] >>
  qexistsl_tac [`cv.type`, `value`] >> simp [] >>
  conj_tac >- metis_tac [CL_Semantics_valueFrontRun_of] >>
  simp [CL_ConstantVal_component_equality]
QED

(* Lean: ConLeche.Semantics.declAxiomRun_of  Semantics_Bridge_DeclRun.lean:166 *)
Theorem CL_Semantics_declAxiomRun_of:
  !(pins:CL_NatOpPinSet list) (env:CL_Env) (env2:CL_Env) (FF:num) (cv:CL_ConstantVal).
    CL_checkDeclKind_CheckM (CL_fueledOps CL_CheckMode_verified FF) pins env (CL_Declaration_axiomDecl cv) =
      CL_Except_ok env2 ==>
    CL_Semantics_DeclAxiomRun FF env cv env2
Proof
  rpt gen_tac >>
  Cases_on `cv.name = CL_quotSoundName` >>
  simp [CL_checkDeclKind_CheckM_def, CL_Semantics_DeclAxiomRun_def] >-
    metis_tac [CL_Semantics_declQuotRunOf] >>
  simp [Once CL_Except_bind_ok] >> strip_tac >>
  drule CL_Semantics_constantValRun_of >> strip_tac >>
  drule CL_checkConstantVal_opName_false >> strip_tac >>
  qexists_tac `cv.type` >>
  `<| name := cv.name; levelParams := cv.levelParams; type := cv.type |> = cv` by
    simp [CL_ConstantVal_component_equality] >>
  fs [AllCaseEqs()] >> metis_tac []
QED
