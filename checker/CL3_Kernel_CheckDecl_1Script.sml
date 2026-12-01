Theory CL3_Kernel_CheckDecl_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Basis CLT3_Kernel_Basis_Names
  CLT3_Kernel_Checker CLT3_Kernel_CheckerBase CLT3_Kernel_CoreDefs CLT3_Kernel_Env CLT3_Kernel_Error
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Name CLT3_Kernel_NatOpPinSet CLT3_Kernel_StdAxioms
  CLT3_Kernel_TrustAxioms CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CL_T3TeleS
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CLT_Kernel_Name CL3_Kernel_Checker_1
  CL3_Kernel_CheckerBase_1 CL3_Kernel_CoreDefs_1 CL3_Kernel_Inductives_BlockTail_1
  CL3_Kernel_Inductives_IotaRead_1 CL3_Kernel_StdAxioms_1 CL3_Kernel_TrustAxioms_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.checkDeclKind  Kernel_CheckDecl.lean:28 *)
Definition CL_checkDeclKind_CheckM_def:
  (CL_checkDeclKind_CheckM : CL_CheckerOps_CheckM -> CL_NatOpPinSet list -> CL_Env -> CL_Declaration -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (pins:CL_NatOpPinSet list)
    (env:CL_Env)
    (CL_Declaration_defnDecl cv value hint) =
    CL_Except_bind (CL_checkConstantVal_CheckM ops env cv T F F) (\(xr:unit).
    CL_Except_bind (CL_checkDefnVal_CheckM ops env cv value hint) (\(env2:CL_Env).
    let xdo_jp = (\(xr1:unit).
             let xdo_jp = (\(xr2:unit). CL_Except_ok env2) in
             if MEM cv.name CL_natDivModNames then
               CL_Except_bind (CL_checkDivModPin_CheckM ops pins env env2 cv.name) (\(xr2:unit). xdo_jp xr2)
             else
               xdo_jp ()) in
    if MEM cv.name CL_natOpNames then
      let xdo_jp1 = (\(xr1:unit).
               case CL_Env_findQ env2 cv.name of
                 SOME (CL_ConstantInfo_defnInfo _ value' _) =>
                     CL_Except_bind (CL_certifyNatEqs_CheckM ops env
                          (MAP
                             (\(eq:CL_Expr # CL_Expr).
                                (CL_Expr_substConst0 cv.name value' (FST eq),
                                 CL_Expr_substConst0 cv.name value' (SND eq)))
                             (CL_natOpEquations 0 cv.name))) (\(ok:bool).
                     if ok then
                       xdo_jp ()
                     else
                       CL_Except_bind (CL_Except_error
                            (CL_CheckError_notImplemented
                               (I (CL_Str "nonstandard structural Nat operation (") ++
                                  CL_Name_render cv.name ++
                                  I (CL_Str ")")))) (\(xr2:unit).
                       xdo_jp xr2))
               | _ =>
                     CL_Except_bind (CL_Except_error
                          (CL_CheckError_internal
                             (I (CL_Str "structural Nat operation not stored (") ++ CL_Name_render cv.name ++
                                I (CL_Str ")")))) (\(xr2:unit).
                     xdo_jp xr2)) in
      if CL_natOpGuard env2 cv.name /\ CL_natOpStoredOk env2 cv.name then
        xdo_jp1 ()
      else
        CL_Except_bind (CL_Except_error
             (CL_CheckError_notImplemented
                (I (CL_Str "nonstandard structural Nat operation environment (") ++ CL_Name_render cv.name ++
                   I (CL_Str ")")))) (\(xr1:unit).
        xdo_jp1 xr1)
    else
      xdo_jp ())) /\
  (CL_checkDeclKind_CheckM : CL_CheckerOps_CheckM -> CL_NatOpPinSet list -> CL_Env -> CL_Declaration -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (pins:CL_NatOpPinSet list)
    (env:CL_Env)
    (CL_Declaration_thmDecl cv value) =
    CL_Except_bind (CL_checkConstantVal_CheckM ops env cv F F F) (\(xr:unit).
    CL_checkThmVal_CheckM ops env cv value) /\
  (CL_checkDeclKind_CheckM : CL_CheckerOps_CheckM -> CL_NatOpPinSet list -> CL_Env -> CL_Declaration -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (pins:CL_NatOpPinSet list)
    (env:CL_Env)
    (CL_Declaration_opaqueDecl cv value) =
    CL_Except_bind (CL_checkConstantVal_CheckM ops env cv F T F) (\(xr:unit).
    CL_Except_bind (CL_checkOpaqueVal_CheckM ops env cv value) (\(env2:CL_Env).
    let xdo_jp = (\(xr1:unit). CL_Except_ok env2) in
    if MEM cv.name CL_reduceOpNames then
      CL_Except_bind (CL_checkReducePin_CheckM ops env env2 cv.name value) (\(xr1:unit). xdo_jp xr1)
    else
      xdo_jp ())) /\
  (CL_checkDeclKind_CheckM : CL_CheckerOps_CheckM -> CL_NatOpPinSet list -> CL_Env -> CL_Declaration -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (pins:CL_NatOpPinSet list)
    (env:CL_Env)
    (CL_Declaration_axiomDecl cv) =
    (if cv.name = CL_quotSoundName then
       CL_checkQuotRecord_CheckM env CL_QuotKind_sound cv
     else
       CL_Except_bind (CL_checkConstantVal_CheckM ops env cv F F T) (\(xr:unit).
       if CL_stdAxiomOk env cv then
         CL_Except_ok <| consts := (CL_ConstantInfo_axiomInfo cv :: env.consts) ; tables := env.tables |>
       else if cv.name = CL_trustCompilerName then
         if CL_trustCompilerOk env cv then
           CL_Except_ok <| consts := (CL_ConstantInfo_axiomInfo cv :: env.consts) ; tables := env.tables |>
         else
           CL_Except_error
             (CL_CheckError_notImplemented
                (I (CL_Str "unsupported Lean.trustCompiler shape (") ++ CL_Name_render cv.name ++
                   I (CL_Str ")")))
       else if cv.name = CL_ofReduceNatName \/ cv.name = CL_ofReduceBoolName then
         if CL_ofReduceAxOk env cv then
           CL_Except_ok <| consts := (CL_ConstantInfo_axiomInfo cv :: env.consts) ; tables := env.tables |>
         else
           CL_Except_error
             (CL_CheckError_notImplemented
                (I (CL_Str "unsupported compiler-trust axiom environment (") ++ CL_Name_render cv.name ++
                   I (CL_Str ")")))
       else if cv.name = CL_propextName \/ cv.name = CL_choiceName then
         CL_Except_error
           (CL_CheckError_notImplemented
              (I (CL_Str "standard axiom shape mismatch (") ++ CL_Name_render cv.name ++ I (CL_Str ")")))
       else if cv.name = CL_sorryAxName then
         CL_Except_ok env
       else
         CL_Except_error (CL_CheckError_notImplemented (CL_nonStdAxiomMsg cv.name)))) /\
  (CL_checkDeclKind_CheckM : CL_CheckerOps_CheckM -> CL_NatOpPinSet list -> CL_Env -> CL_Declaration -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (pins:CL_NatOpPinSet list)
    (env:CL_Env)
    (CL_Declaration_indDecl block nP) =
    (if CL_indParamsOk nP block then
       case CL_readBlock nP block of
         CL_Except_ok p =>
             CL_Except_bind (CL_checkBlock_CheckM ops env block p) (\(env':CL_Env).
             case CL_blockReadsOk (CL_Env_findQ env') p of
               CL_Except_ok _ => CL_Except_ok env'
             | CL_Except_error e => CL_Except_error e)
       | CL_Except_error e => CL_Except_error e
     else
       CL_Except_error (CL_CheckError_invalid (CL_Str "number of parameters mismatch"))) /\
  (CL_checkDeclKind_CheckM : CL_CheckerOps_CheckM -> CL_NatOpPinSet list -> CL_Env -> CL_Declaration -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (pins:CL_NatOpPinSet list)
    (env:CL_Env)
    (CL_Declaration_quotDecl k cv) =
    CL_checkQuotRecord_CheckM env k cv
End

(* Lean: ConLeche.checkDecl  Kernel_CheckDecl.lean:172 *)
Definition CL_checkDecl_CheckM_def:
  (CL_checkDecl_CheckM : CL_CheckMode -> CL_CheckerOps_CheckM -> CL_NatOpPinSet list -> CL_Env -> CL_Declaration -> (CL_CheckError, CL_Env) CL_Except)
    (xmode:CL_CheckMode)
    (ops:CL_CheckerOps_CheckM)
    (pins:CL_NatOpPinSet list)
    (env:CL_Env)
    (d:CL_Declaration) =
    CL_Except_bind (CL_checkDeclKind_CheckM ops pins env d) (\(env2:CL_Env).
    let xdo_jp = (\(xr:unit). CL_Except_ok env2) in
    if CL_basisNamesOk d then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error (CL_basisNamesError d)) (\(xr:unit). xdo_jp xr))
End
