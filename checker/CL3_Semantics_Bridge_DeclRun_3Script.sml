Theory CL3_Semantics_Bridge_DeclRun_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_NatOpPinSet CLT_Kernel_Expr CLT3_Kernel_Name
  CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_ExprOps CLT3_Kernel_CoreDefs CL_Kernel_Name_1 CLT_Kernel_Level
  CLT3_Kernel_Checker CL3_Kernel_CoreDefs_1 CL3_Semantics_Decl_1 CL3_Kernel_CheckerBase_1
  CL3_Kernel_TypeChecker_1 CL3_Semantics_Bridge_Decl_1 CL3_Kernel_Checker_1 CL3_Semantics_DeclRun_1
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Kernel_CheckDecl_1
  CL3_Semantics_Bridge_DeclRun_1 CL3_Semantics_Bridge_DeclRun_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem defn_value_run:
  !env FF cv value hint stored.
    CL_checkDefnVal_CheckM (CL_fueledOps CL_CheckMode_verified FF)
      env cv value hint = CL_Except_ok stored ==>
    stored = <| consts := CL_ConstantInfo_defnInfo cv value hint :: env.consts;
                tables := env.tables |> /\
    CL_Semantics_ValueFrontRun FF env cv value cv.type value
Proof
  rpt gen_tac >>
  simp [CL_checkDefnVal_CheckM_def, LET_THM, CL_Except_bind_simps] >>
  Cases_on `CL_Expr_looseBVarsBounded 0 value` >> simp [] >>
  Cases_on `CL_Expr_hasFvar value` >> simp [] >>
  Cases_on `CL_Expr_allLevelParamsDefined cv.levelParams value` >> simp [] >>
  Cases_on `CL_Expr_constsResolve env value` >>
  simp [CL_fueledOps_def, CL_Except_bind_ok] >> rpt strip_tac >>
  qpat_x_assum `(if b then _ else _) = _` mp_tac >>
  IF_CASES_TAC >> simp [] >> disch_tac >> gvs [] >>
  metis_tac [CL_Semantics_valueFrontRun_of]
QED

Theorem defn_pin_finish:
  !pins env FF stored c cv value hint env2.
    CL_Env_findQ stored c = SOME (CL_ConstantInfo_defnInfo cv value hint) ==>
    (if MEM c CL_natDivModNames then
       CL_Except_bind (CL_checkDivModPin_CheckM
         (CL_fueledOps CL_CheckMode_verified FF) pins env stored c)
         (\u. CL_Except_ok stored)
     else CL_Except_ok stored) = CL_Except_ok env2 ==>
    env2 = stored /\
    (MEM c CL_natDivModNames ==> CL_Semantics_DivModPinRun FF env stored c value)
Proof
  rpt gen_tac >> disch_tac >>
  Cases_on `MEM c CL_natDivModNames` >>
  simp [CL_Except_bind_ok, oneTheory.one] >>
  metis_tac [CL_Semantics_divModPinRun_of]
QED

(* Lean: ConLeche.Semantics.declDefnRun_of  Semantics_Bridge_DeclRun.lean:296 *)
Theorem CL_Semantics_declDefnRun_of:
  !(pins:CL_NatOpPinSet list) (env:CL_Env) (env2:CL_Env) (FF:num) (cv:CL_ConstantVal) (value:CL_Expr) (hint:CL_ReducibilityHint).
    CL_checkDeclKind_CheckM (CL_fueledOps CL_CheckMode_verified FF) pins env
      (CL_Declaration_defnDecl cv value hint) =
      CL_Except_ok env2 ==>
    CL_Semantics_DeclDefnRun FF env cv value hint env2
Proof
  rpt gen_tac >>
  simp [CL_checkDeclKind_CheckM_def, LET_THM, CL_Except_bind_simps,
        Once CL_Except_bind_ok] >>
  strip_tac >>
  qpat_x_assum `CL_Except_bind _ _ = _` mp_tac >>
  simp [Once CL_Except_bind_ok] >>
  disch_then (qx_choose_then `stored` strip_assume_tac) >>
  `CL_Semantics_ConstantValRun FF env cv cv.type` by
    metis_tac [CL_Semantics_constantValRun_of, oneTheory.one] >>
  qpat_x_assum `CL_checkDefnVal_CheckM _ _ _ _ _ = _`
    (strip_assume_tac o MATCH_MP (SPEC_ALL defn_value_run)) >>
  `CL_Env_findQ stored cv.name = SOME (CL_ConstantInfo_defnInfo cv value hint)` by
    simp [CL_Env_findQ_cons, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  simp_tac bool_ss [CL_Semantics_DeclDefnRun_def] >>
  qexistsl_tac [`cv.type`, `value`] >>
  `(<| name := (cv:CL_ConstantVal).name; levelParams := cv.levelParams;
       type := cv.type |> : CL_ConstantVal) = cv` by
    simp [CL_ConstantVal_component_equality] >>
  pop_assum (fn eta => simp_tac bool_ss [eta]) >>
  conj_tac >- (first_assum ACCEPT_TAC) >>
  conj_tac >- (first_assum ACCEPT_TAC) >>
  qpat_x_assum `(if MEM _ CL_natOpNames then _ else _) = _` mp_tac >>
  IF_CASES_TAC
  >- (IF_CASES_TAC >> simp [Once CL_Except_bind_ok] >>
      disch_then (qx_choose_then `cert` strip_assume_tac) >>
      Cases_on `cert` >> fs [] >>
      imp_res_tac CL_Semantics_natEqsRun_of_certs >>
      metis_tac [defn_pin_finish])
  >- (strip_tac >> metis_tac [defn_pin_finish])
QED
