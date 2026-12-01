Theory CL3_Verify_Cached_BridgeCSDecl_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Cached_StateC CLT_Kernel_Env CLT3_Kernel_Name CLT_Kernel_Name CLT3_Kernel_FEnv
  CLT3_Kernel_DeclCheck CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Level
  CL3_Verify_CheckerF_1 CL3_Verify_CheckerF_2 CL3_Verify_CheckerF_3 CL3_Kernel_Checker_1 CL3_Verify_EnvBound_1
  CL3_Kernel_Inductives_StructInstall_1 CL3_Verify_Cached_BridgeCS4_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.ite_bindC  Verify_Cached_BridgeCSDecl.lean:36 *)
Theorem CL_Cached_ite_bindC:
  !(c:bool) (a:CL_Cached_CState -> (CL_CheckError, 'alpha # CL_Cached_CState) CL_Except) (b:CL_Cached_CState -> (CL_CheckError, 'alpha # CL_Cached_CState) CL_Except) (f:'alpha -> CL_Cached_CState -> (CL_CheckError, 'beta # CL_Cached_CState) CL_Except).
    CL_StateT_bind (if c then a else b) f = (if c then CL_StateT_bind a f else CL_StateT_bind b f)
Proof
  Cases_on `c` >> simp []
QED

(* Lean: ConLeche.Cached.installBasisDeclF_pushC  Verify_Cached_BridgeCSDecl.lean:42 *)
Theorem CL_Cached_installBasisDeclF_pushC:
  !(env:CL_Env) (ci:CL_ConstantInfo).
    CL_installBasisDeclF (CL_mkFEnv env) ci =
      CL_StateT_bind (CL_installBasisDecl_CheckCM env ci) (\(e:CL_Env). CL_StateT_pure (CL_mkFEnv e))
Proof
  simp [CL_installBasisDeclF_def, CL_installBasisDecl_CheckCM_def,
        CL_mkFEnv_findQ, CL_push_mkFEnv, CL_Cached_ite_bindC,
        CL_StateT_bind_pure, CL_StateT_bind_throw]
QED

(* Lean: ConLeche.Cached.checkStructProjTableS_run  Verify_Cached_BridgeCSDecl.lean:50 *)
Theorem CL_Cached_checkStructProjTableS_run:
  !(t:CL_ProjTable) (env:CL_Env) (s0:CL_Cached_CState) (u:unit) (s':CL_Cached_CState).
    CL_checkStructProjTable_CheckCM t env s0 = CL_Except_ok (u, s') ==>
    s' = s0 /\ CL_checkStructProjTable_CheckM t env = CL_Except_ok ()
Proof
  simp [CL_checkStructProjTable_CheckCM_def, CL_checkStructProjTable_CheckM_def,
        CL_StateT_bind_throw, CL_Except_bind_simps] >>
  rpt gen_tac >> rpt (COND_CASES_TAC >>
    simp [CL_StateT_pure_apply, CL_StateT_throw_apply])
