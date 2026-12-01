Theory CL3_Verify_BridgeDecl_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Basis CLT3_Kernel_Checker
  CLT3_Kernel_CheckerBase CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_StreamRecs CLT3_Kernel_Inductives_SumInstall
  CLT3_Kernel_NatOpPinSet CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_BlockTail
  CL3_Kernel_CheckDecl_1 CL3_Kernel_Checker_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_DeclCheck_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_BlockTail_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_StreamRecs_1
  CL3_Kernel_Inductives_StructInstall_1 CL3_Kernel_Inductives_SumInstall_1 CL3_Kernel_TypeChecker_1
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4
  CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8
  CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: FueledM instance of ConLeche.checkBlockPass (monad-generic Lean def; copy of the CheckM instance with the FueledM bind/pure/throw) *)
Definition CL_checkBlockPass_CheckM_def:
  (CL_checkBlockPass_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> bool -> num -> (CL_CheckError, CL_Env CL_BlockPass) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p0:CL_BlockShape)
    (isRec:bool) =
    CL_FueledM_bind (CL_checkBlockInds_FueledM ops env p0 isRec) (\(xx:CL_Env # CL_BlockShape).
    let ((env1:CL_Env), (p1:CL_BlockShape)) = xx in
    CL_FueledM_bind (CL_checkBlockCtors_FueledM ops env1 env1 p1 p1.members) (\(xr:unit).
    CL_FueledM_bind (CL_blockNestCtx_FueledM p1 (CL_Env_findQ env1)) (\(xx1:CL_NestCtx # CL_Expr list).
    let ((ctx:CL_NestCtx), (holes:CL_Expr list)) = xx1 in
    CL_FueledM_bind (CL_checkBlockClasses_FueledM ops (CL_mkFEnv env1) p1 ctx.params) (\(xx2:CL_ClassRead # CL_TargetMajor list).
    let ((rd:CL_ClassRead), (Ms:CL_TargetMajor list)) = xx2 in
    CL_FueledM_bind (CL_checkBlockPositivity_FueledM ops env1 (CL_Env_findQ env1) p1) (\(xx3:(CL_NestFieldKind list # CL_Expr) list list # CL_NestState).
    let ((outs:(CL_NestFieldKind list # CL_Expr) list list), (pos:CL_NestState)) = xx3 in
    CL_FueledM_bind (CL_nestSeeds_FueledM ops env1 ctx (CL_classSeeds ctx holes Ms) pos) (\(st:CL_NestState).
    CL_FueledM_pure
      <| env1 := env1 ;
         p := p1 ;
         kinds := CL_nestOutKinds outs ;
         params := ctx.params ;
         rd := rd ;
         cls := Ms ;
         tbl := st.ctorNfs |>))))))
End

(* Lean: ConLeche.checkBlockPass_datF  Verify_BridgeDecl.lean:893 *)
Theorem CL_checkBlockPass_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (isRec:bool) (FF:num).
    CL_checkBlockPass_FueledM (CL_fueledOpsM mode) env p isRec FF =
      CL_checkBlockPass_CheckM (CL_fueledOps mode FF) env p isRec
Proof
  simp [CL_checkBlockPass_CheckM_def,
        CL3_Kernel_Inductives_BlockTail_1Theory.CL_checkBlockPass_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, UNCURRY,
        CL_checkBlockInds_datF, CL_checkBlockCtors_datF, CL_blockNestCtx_datF,
        CL_checkBlockClasses_datF, CL_FEnv_ok_mkFEnv,
        CL_checkBlockPositivity_datF, CL_nestSeeds_datF]
QED
