Theory CL3_Verify_BridgeDecl_18
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Basis CLT3_Kernel_Checker
  CLT3_Kernel_CheckerBase CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_StreamRecs CLT3_Kernel_Inductives_SumInstall
  CLT3_Kernel_NatOpPinSet CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_TrustAxioms CLT_Kernel_CoreDefs CLT3_Kernel_Name
  CLT3_Kernel_Basis_Names CLT3_Kernel_StdAxioms CLT3_Kernel_CoreDefs CLT_Kernel_Basis_Names
  CL3_Kernel_CheckDecl_1 CL3_Kernel_Checker_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_DeclCheck_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_BlockTail_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_StreamRecs_1
  CL3_Kernel_Inductives_StructInstall_1 CL3_Kernel_Inductives_SumInstall_1 CL3_Kernel_TypeChecker_1
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Kernel_StdAxioms_1 CL3_Kernel_CoreDefs_1 CL3_Kernel_Inductives_IotaRead_1 CL3_Kernel_TrustAxioms_1
  CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4
  CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8
  CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12
  CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16
  CL3_Verify_BridgeDecl_17
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: FueledM instance of ConLeche.checkDeclKind (monad-generic Lean def; copy of the CheckM instance with the FueledM bind/pure/throw) *)
Definition CL_checkDeclKind_CheckM_def:
  (CL_checkDeclKind_FueledM : CL_CheckerOps_FueledM -> CL_NatOpPinSet list -> CL_Env -> CL_Declaration -> num -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (pins:CL_NatOpPinSet list)
    (env:CL_Env)
    (CL_Declaration_defnDecl cv value hint) =
    CL_FueledM_bind (CL_checkConstantVal_FueledM ops env cv T F F) (\(xr:unit).
    CL_FueledM_bind (CL_checkDefnVal_FueledM ops env cv value hint) (\(env2:CL_Env).
    let xdo_jp = (\(xr1:unit).
             let xdo_jp = (\(xr2:unit). CL_FueledM_pure env2) in
             if MEM cv.name CL_natDivModNames then
               CL_FueledM_bind (CL_checkDivModPin_FueledM ops pins env env2 cv.name) (\(xr2:unit). xdo_jp xr2)
             else
               xdo_jp ()) in
    if MEM cv.name CL_natOpNames then
      let xdo_jp1 = (\(xr1:unit).
               case CL_Env_findQ env2 cv.name of
                 SOME (CL_ConstantInfo_defnInfo _ value' _) =>
                     CL_FueledM_bind (CL_certifyNatEqs_FueledM ops env
                          (MAP
                             (\(eq:CL_Expr # CL_Expr).
                                (CL_Expr_substConst0 cv.name value' (FST eq),
                                 CL_Expr_substConst0 cv.name value' (SND eq)))
                             (CL_natOpEquations 0 cv.name))) (\(ok:bool).
                     if ok then
                       xdo_jp ()
                     else
                       CL_FueledM_bind (CL_FueledM_throw
                            (CL_CheckError_notImplemented
                               (I (CL_Str "nonstandard structural Nat operation (") ++
                                  CL_Name_render cv.name ++
                                  I (CL_Str ")")))) (\(xr2:unit).
                       xdo_jp xr2))
               | _ =>
                     CL_FueledM_bind (CL_FueledM_throw
                          (CL_CheckError_internal
                             (I (CL_Str "structural Nat operation not stored (") ++ CL_Name_render cv.name ++
                                I (CL_Str ")")))) (\(xr2:unit).
                     xdo_jp xr2)) in
      if CL_natOpGuard env2 cv.name /\ CL_natOpStoredOk env2 cv.name then
        xdo_jp1 ()
      else
        CL_FueledM_bind (CL_FueledM_throw
             (CL_CheckError_notImplemented
                (I (CL_Str "nonstandard structural Nat operation environment (") ++ CL_Name_render cv.name ++
                   I (CL_Str ")")))) (\(xr1:unit).
        xdo_jp1 xr1)
    else
      xdo_jp ())) /\
  (CL_checkDeclKind_FueledM : CL_CheckerOps_FueledM -> CL_NatOpPinSet list -> CL_Env -> CL_Declaration -> num -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (pins:CL_NatOpPinSet list)
    (env:CL_Env)
    (CL_Declaration_thmDecl cv value) =
    CL_FueledM_bind (CL_checkConstantVal_FueledM ops env cv F F F) (\(xr:unit).
    CL_checkThmVal_FueledM ops env cv value) /\
  (CL_checkDeclKind_FueledM : CL_CheckerOps_FueledM -> CL_NatOpPinSet list -> CL_Env -> CL_Declaration -> num -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (pins:CL_NatOpPinSet list)
    (env:CL_Env)
    (CL_Declaration_opaqueDecl cv value) =
    CL_FueledM_bind (CL_checkConstantVal_FueledM ops env cv F T F) (\(xr:unit).
    CL_FueledM_bind (CL_checkOpaqueVal_FueledM ops env cv value) (\(env2:CL_Env).
    let xdo_jp = (\(xr1:unit). CL_FueledM_pure env2) in
    if MEM cv.name CL_reduceOpNames then
      CL_FueledM_bind (CL_checkReducePin_FueledM ops env env2 cv.name value) (\(xr1:unit). xdo_jp xr1)
    else
      xdo_jp ())) /\
  (CL_checkDeclKind_FueledM : CL_CheckerOps_FueledM -> CL_NatOpPinSet list -> CL_Env -> CL_Declaration -> num -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (pins:CL_NatOpPinSet list)
    (env:CL_Env)
    (CL_Declaration_axiomDecl cv) =
    (if cv.name = CL_quotSoundName then
       CL_checkQuotRecord_FueledM env CL_QuotKind_sound cv
     else
       CL_FueledM_bind (CL_checkConstantVal_FueledM ops env cv F F T) (\(xr:unit).
       if CL_stdAxiomOk env cv then
         CL_FueledM_pure <| consts := (CL_ConstantInfo_axiomInfo cv :: env.consts) ; tables := env.tables |>
       else if cv.name = CL_trustCompilerName then
         if CL_trustCompilerOk env cv then
           CL_FueledM_pure <| consts := (CL_ConstantInfo_axiomInfo cv :: env.consts) ; tables := env.tables |>
         else
           CL_FueledM_throw
             (CL_CheckError_notImplemented
                (I (CL_Str "unsupported Lean.trustCompiler shape (") ++ CL_Name_render cv.name ++
                   I (CL_Str ")")))
       else if cv.name = CL_ofReduceNatName \/ cv.name = CL_ofReduceBoolName then
         if CL_ofReduceAxOk env cv then
           CL_FueledM_pure <| consts := (CL_ConstantInfo_axiomInfo cv :: env.consts) ; tables := env.tables |>
         else
           CL_FueledM_throw
             (CL_CheckError_notImplemented
                (I (CL_Str "unsupported compiler-trust axiom environment (") ++ CL_Name_render cv.name ++
                   I (CL_Str ")")))
       else if cv.name = CL_propextName \/ cv.name = CL_choiceName then
         CL_FueledM_throw
           (CL_CheckError_notImplemented
              (I (CL_Str "standard axiom shape mismatch (") ++ CL_Name_render cv.name ++ I (CL_Str ")")))
       else if cv.name = CL_sorryAxName then
         CL_FueledM_pure env
       else
         CL_FueledM_throw (CL_CheckError_notImplemented (CL_nonStdAxiomMsg cv.name)))) /\
  (CL_checkDeclKind_FueledM : CL_CheckerOps_FueledM -> CL_NatOpPinSet list -> CL_Env -> CL_Declaration -> num -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (pins:CL_NatOpPinSet list)
    (env:CL_Env)
    (CL_Declaration_indDecl block nP) =
    (if CL_indParamsOk nP block then
       case CL_readBlock nP block of
         CL_Except_ok p =>
             CL_FueledM_bind (CL_checkBlock_FueledM ops env block p) (\(env':CL_Env).
             case CL_blockReadsOk (CL_Env_findQ env') p of
               CL_Except_ok _ => CL_FueledM_pure env'
             | CL_Except_error e => CL_FueledM_throw e)
       | CL_Except_error e => CL_FueledM_throw e
     else
       CL_FueledM_throw (CL_CheckError_invalid (CL_Str "number of parameters mismatch"))) /\
  (CL_checkDeclKind_FueledM : CL_CheckerOps_FueledM -> CL_NatOpPinSet list -> CL_Env -> CL_Declaration -> num -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (pins:CL_NatOpPinSet list)
    (env:CL_Env)
    (CL_Declaration_quotDecl k cv) =
    CL_checkQuotRecord_FueledM env k cv
End

(* Lean: ConLeche.checkDeclKind_datF  Verify_BridgeDecl.lean:1187 *)
Theorem CL_checkDeclKind_datF:
  !(mode:CL_CheckMode) (pins:CL_NatOpPinSet list) (env:CL_Env) (d:CL_Declaration) (FF:num).
    CL_checkDeclKind_FueledM (CL_fueledOpsM mode) pins env d FF =
      CL_checkDeclKind_CheckM (CL_fueledOps mode FF) pins env d
Proof
  rpt gen_tac >> Cases_on ‘d’ >>
  simp [CL_checkDeclKind_CheckM_def, CL3_Kernel_CheckDecl_1Theory.CL_checkDeclKind_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
        COND_RATOR, CL_Except_bind_simps, CL_checkConstantVal_datF,
        CL_checkDefnVal_datF, CL_checkThmVal_datF, CL_checkOpaqueVal_datF,
        CL_certifyNatEqs_datF, CL_checkDivModPin_datF, CL_checkReducePin_datF,
        CL_checkQuotRecord_datF, CL_checkBlock_datF]
  >- (AP_TERM_TAC >> simp [FUN_EQ_THM] >> rpt gen_tac >>
      AP_TERM_TAC >> simp [FUN_EQ_THM] >> rpt gen_tac >>
      BasicProvers.EVERY_CASE_TAC >> simp [])
  >- (IF_CASES_TAC >> simp [] >>
      CASE_TAC >> simp [CL_FueledM_throw_def, CL_checkBlock_datF] >>
      AP_TERM_TAC >> simp [FUN_EQ_THM] >> rpt gen_tac >>
      BasicProvers.EVERY_CASE_TAC >> simp [CL_FueledM_pure_def, CL_FueledM_throw_def])
QED
