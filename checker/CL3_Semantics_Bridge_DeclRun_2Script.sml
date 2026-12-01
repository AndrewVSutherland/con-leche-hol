Theory CL3_Semantics_Bridge_DeclRun_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_NatOpPinSet
  CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_Name CLT_Kernel_CoreDefs CLT3_Kernel_Env CLT_Kernel_ExprOps
  CL_Kernel_Name_1 CLT_Kernel_Level CL3_Kernel_CheckerBase_1 CL3_Kernel_TypeChecker_1 CL3_Semantics_DeclRun_1
  CL3_Verify_Extend_Inversions_1 CL3_Kernel_Checker_1 CL3_Kernel_CheckDecl_1 CL3_Semantics_Bridge_DeclRun_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.declOpaqueRun_of  Semantics_Bridge_DeclRun.lean:227 *)
Theorem CL_Semantics_declOpaqueRun_of:
  !(pins:CL_NatOpPinSet list) (env:CL_Env) (env2:CL_Env) (FF:num) (cv:CL_ConstantVal) (value:CL_Expr).
    CL_checkDeclKind_CheckM (CL_fueledOps CL_CheckMode_verified FF) pins env
      (CL_Declaration_opaqueDecl cv value) =
      CL_Except_ok env2 ==>
    CL_Semantics_DeclOpaqueRun FF env cv value env2
Proof
  rpt gen_tac >>
  simp [CL_checkDeclKind_CheckM_def, CL_Except_bind_ok] >>
  rpt strip_tac >>
  qpat_x_assum `CL_checkOpaqueVal_CheckM _ _ _ _ = _` mp_tac >>
  simp [CL_checkOpaqueVal_CheckM_def, CL_fueledOps_def, CL_Except_bind_ok,
        CL_Except_bind_simps] >>
  Cases_on `CL_Expr_looseBVarsBounded 0 value` >>
  Cases_on `CL_Expr_hasFvar value` >>
  Cases_on `CL_Expr_allLevelParamsDefined cv.levelParams value` >>
  Cases_on `CL_Expr_constsResolve env value` >>
  simp [CL_Except_bind_simps, CL_Except_bind_ok] >>
  rpt strip_tac >>
  Cases_on `r` >> gvs [] >>
  simp [CL_Semantics_DeclOpaqueRun_def] >>
  conj_tac >- metis_tac [CL_checkConstantVal_opName_false] >>
  qexistsl_tac [`cv.type`, `value`] >>
  conj_tac >- metis_tac [CL_Semantics_constantValRun_of] >>
  conj_tac >- metis_tac [CL_Semantics_valueFrontRun_of] >>
  Cases_on `MEM cv.name CL_reduceOpNames` >>
  gvs [CL_Except_bind_ok, CL_ConstantVal_component_equality] >>
  metis_tac [CL_Semantics_reducePinRun_of]
QED
