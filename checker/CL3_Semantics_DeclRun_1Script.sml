Theory CL3_Semantics_DeclRun_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT3_Kernel_Level CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Env CLT_Kernel_CoreDefs
  CLT_Kernel_Level CLT3_Kernel_NatOpPinSet CLT_Kernel_Name CLT3_Kernel_Checker CLT3_Kernel_TrustAxioms
  CLT3_Kernel_CoreDefs CLT3_Kernel_Basis_Names CLT3_Kernel_StdAxioms CLT_Kernel_Basis_Names CLT3_Kernel_Basis
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Kernel_TypeChecker_1 CL3_Kernel_Checker_1
  CL3_Kernel_CheckerBase_1 CL3_Kernel_TrustAxioms_1 CL3_Kernel_CoreDefs_1 CL3_Semantics_Decl_1
  CL3_Kernel_StdAxioms_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.stored_syntax  Semantics_DeclRun.lean:50 *)
Theorem CL_Semantics_stored_syntax:
  !(e:CL_Expr) (e':CL_Expr).
    e' = e ==>
    ~CL_Expr_hasFvar e ==>
    CL_Expr_looseBVarsBounded 0 e ==>
    ~CL_Expr_hasFvar e' /\ CL_Expr_looseBVarsBounded 0 e'
Proof
  simp []
QED

(* Lean: ConLeche.Semantics.ConstantValRun  Semantics_DeclRun.lean:59 *)
Definition CL_Semantics_ConstantValRun_def:
  (CL_Semantics_ConstantValRun : num -> CL_Env -> CL_ConstantVal -> CL_Expr -> bool) (FF:num) (env:CL_Env)
    (cv:CL_ConstantVal)
    (type':CL_Expr) <=>
    IS_NONE (CL_Env_findQ env cv.name) /\
    CL_Name_nodup cv.levelParams /\
    CL_Expr_looseBVarsBounded 0 cv.type /\
    ~CL_Expr_hasFvar cv.type /\
    type' = cv.type /\
    CL_Expr_allLevelParamsDefined cv.levelParams type' /\
    CL_Expr_constsResolve env type' /\
    (?(stype:CL_Expr) (u:CL_Level).
       CL_inferTypeCore CL_CheckMode_verified F env FF 0 type' = CL_Except_ok stype /\
       CL_ensureSortCore CL_CheckMode_verified F env FF 0 stype = CL_Except_ok u) /\
    CL_LitShapeAt cv
End

(* Lean: ConLeche.Semantics.ValueFrontRun  Semantics_DeclRun.lean:73 *)
Definition CL_Semantics_ValueFrontRun_def:
  (CL_Semantics_ValueFrontRun : num -> CL_Env -> CL_ConstantVal -> CL_Expr -> CL_Expr -> CL_Expr -> bool)
    (FF:num)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (value:CL_Expr)
    (type':CL_Expr)
    (value':CL_Expr) <=>
    CL_Expr_looseBVarsBounded 0 value /\
    ~CL_Expr_hasFvar value /\
    value' = value /\
    CL_Expr_allLevelParamsDefined cv.levelParams value' /\
    CL_Expr_constsResolve env value' /\
    (?(vtype:CL_Expr).
       CL_inferTypeCore CL_CheckMode_verified F env FF 0 value' = CL_Except_ok vtype /\
       CL_isDefEqCore CL_CheckMode_verified F env FF 0 vtype type' = CL_Except_ok T)
End

(* Lean: ConLeche.Semantics.DivModPinRun  Semantics_DeclRun.lean:86 *)
Definition CL_Semantics_DivModPinRun_def:
  (CL_Semantics_DivModPinRun : num -> CL_Env -> CL_Env -> CL_Name -> CL_Expr -> bool) (FF:num) (env:CL_Env)
    (env2:CL_Env)
    (c:CL_Name)
    (value':CL_Expr) <=>
    CL_divModEnvGuard env2 c /\
    (?(ps:CL_NatOpPinSet).
       CL_divModPinGuard ps env c /\
       CL_divModCertsGuard ps env c value' /\
       CL_checkDivModCerts_CheckM (CL_fueledOps CL_CheckMode_verified FF) env c value'
         (CL_divModCertStmts c)
         (CL_divModCertProofs ps c) =
         CL_Except_ok T)
End

(* Lean: ConLeche.Semantics.ReducePinRun  Semantics_DeclRun.lean:109 *)
Definition CL_Semantics_ReducePinRun_def:
  (CL_Semantics_ReducePinRun : num -> CL_Env -> CL_Env -> CL_Name -> CL_Expr -> bool) (FF:num) (env:CL_Env)
    (env2:CL_Env)
    (c:CL_Name)
    (value:CL_Expr) <=>
    CL_reduceStoredOk env2 c /\
    CL_reduceElemOk env c /\
    CL_reducePinGuard env c /\
    CL_isDefEqCore CL_CheckMode_verified F env FF 1 (CL_Expr_app value (CL_reduceCertVar c))
      (CL_reduceCertVar c) =
      CL_Except_ok T
End

(* Lean: ConLeche.Semantics.DeclDefnRun  Semantics_DeclRun.lean:121 *)
Definition CL_Semantics_DeclDefnRun_def:
  (CL_Semantics_DeclDefnRun : num -> CL_Env -> CL_ConstantVal -> CL_Expr -> CL_ReducibilityHint -> CL_Env -> bool)
    (FF:num)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (value:CL_Expr)
    (hint:CL_ReducibilityHint)
    (env2:CL_Env) <=>
    ?(type':CL_Expr) (value':CL_Expr).
      CL_Semantics_ConstantValRun FF env cv type' /\
      CL_Semantics_ValueFrontRun FF env cv value type' value' /\
      env2 =
        <| consts := (CL_ConstantInfo_defnInfo
                      (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal)
                      value'
                      hint ::
                      env.consts) ;
           tables := env.tables |> /\
      (MEM cv.name CL_natOpNames ==>
       CL_natOpGuard env2 cv.name /\
       CL_natOpStoredOk env2 cv.name /\
       CL_Semantics_NatEqsRun FF env
         (MAP
            (\(eq:CL_Expr # CL_Expr).
               (CL_Expr_substConst0 cv.name value' (FST eq), CL_Expr_substConst0 cv.name value' (SND eq)))
            (CL_natOpEquations 0 cv.name))) /\
      (MEM cv.name CL_natDivModNames ==> CL_Semantics_DivModPinRun FF env env2 cv.name value')
End

(* Lean: ConLeche.Semantics.DeclThmRun  Semantics_DeclRun.lean:140 *)
Definition CL_Semantics_DeclThmRun_def:
  (CL_Semantics_DeclThmRun : num -> CL_Env -> CL_ConstantVal -> CL_Expr -> CL_Env -> bool) (FF:num)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (value:CL_Expr)
    (env2:CL_Env) <=>
    ~CL_natOpName cv.name /\
    (?(type':CL_Expr) (value':CL_Expr).
       CL_Semantics_ConstantValRun FF env cv type' /\
       (?(stype:CL_Expr) (u:CL_Level).
          CL_inferTypeCore CL_CheckMode_verified F env FF 0 type' = CL_Except_ok stype /\
          CL_ensureSortCore CL_CheckMode_verified F env FF 0 stype = CL_Except_ok u /\
          CL_Level_isEquiv u CL_Level_zero = SOME T) /\
       CL_Semantics_ValueFrontRun FF env cv value type' value' /\
       env2 =
         <| consts := (CL_ConstantInfo_thmInfo
                       (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ::
                       env.consts) ;
            tables := env.tables |>)
End

(* Lean: ConLeche.Semantics.PropTypeRun  Semantics_DeclRun.lean:155 *)
Definition CL_Semantics_PropTypeRun_def:
  (CL_Semantics_PropTypeRun : CL_Env -> CL_Expr -> bool) (env:CL_Env) (ty:CL_Expr) <=>
    ?(FF:num) (stype:CL_Expr) (u:CL_Level).
      CL_inferTypeCore CL_CheckMode_verified F env FF 0 ty = CL_Except_ok stype /\
      CL_ensureSortCore CL_CheckMode_verified F env FF 0 stype = CL_Except_ok u /\
      CL_Level_isEquiv u CL_Level_zero = SOME T
End

(* Lean: ConLeche.Semantics.DeclOpaqueRun  Semantics_DeclRun.lean:164 *)
Definition CL_Semantics_DeclOpaqueRun_def:
  (CL_Semantics_DeclOpaqueRun : num -> CL_Env -> CL_ConstantVal -> CL_Expr -> CL_Env -> bool) (FF:num)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (value:CL_Expr)
    (env2:CL_Env) <=>
    ~CL_natOpName cv.name /\
    (?(type':CL_Expr) (value':CL_Expr).
       CL_Semantics_ConstantValRun FF env cv type' /\
       CL_Semantics_ValueFrontRun FF env cv value type' value' /\
       env2 =
         <| consts := (CL_ConstantInfo_axiomInfo
                       (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) ::
                       env.consts) ;
            tables := env.tables |> /\
       (MEM cv.name CL_reduceOpNames ==> CL_Semantics_ReducePinRun FF env env2 cv.name value))
End

(* Lean: ConLeche.Semantics.DeclAxiomRun  Semantics_DeclRun.lean:175 *)
Definition CL_Semantics_DeclAxiomRun_def:
  (CL_Semantics_DeclAxiomRun : num -> CL_Env -> CL_ConstantVal -> CL_Env -> bool) (FF:num) (env:CL_Env)
    (cv:CL_ConstantVal)
    (env2:CL_Env) <=>
    cv.name = CL_quotSoundName /\ CL_Semantics_DeclQuotRun env CL_QuotKind_sound cv env2 \/
    cv.name <> CL_quotSoundName /\
    (?(type':CL_Expr).
       ~CL_natOpName cv.name /\
       CL_Semantics_ConstantValRun FF env cv type' /\
       (let cv1 = (<| name := cv.name ; levelParams := cv.levelParams ; type := type' |> : CL_ConstantVal) in
        CL_stdAxiomOk env cv1 /\
        env2 = <| consts := (CL_ConstantInfo_axiomInfo cv1 :: env.consts) ; tables := env.tables |> \/
        cv1.name = CL_trustCompilerName /\
        CL_trustCompilerOk env cv1 /\
        env2 = <| consts := (CL_ConstantInfo_axiomInfo cv1 :: env.consts) ; tables := env.tables |> \/
        (cv1.name = CL_ofReduceNatName \/ cv1.name = CL_ofReduceBoolName) /\
        CL_ofReduceAxOk env cv1 /\
        env2 = <| consts := (CL_ConstantInfo_axiomInfo cv1 :: env.consts) ; tables := env.tables |> \/
        ~CL_stdAxiomOk env cv1 /\
        cv1.name <> CL_trustCompilerName /\
        cv1.name <> CL_ofReduceNatName /\
        cv1.name <> CL_ofReduceBoolName /\
        cv1.name <> CL_propextName /\
        cv1.name <> CL_choiceName /\
        cv1.name = CL_sorryAxName /\
        env2 = env))
End

(* Lean: ConLeche.Semantics.DeclKindRun  Semantics_DeclRun.lean:203 *)
Definition CL_Semantics_DeclKindRun_def:
  ((CL_Semantics_DeclKindRun : num -> (CL_ConstantInfo list -> num -> CL_Env -> bool) -> CL_Env -> CL_Declaration -> CL_Env -> bool)
     (FF:num)
     (Ind:CL_ConstantInfo list -> num -> CL_Env -> bool)
     (env:CL_Env)
     (CL_Declaration_defnDecl cv value hint)
     (env2:CL_Env) <=>
     CL_Semantics_DeclDefnRun FF env cv value hint env2) /\
  ((CL_Semantics_DeclKindRun : num -> (CL_ConstantInfo list -> num -> CL_Env -> bool) -> CL_Env -> CL_Declaration -> CL_Env -> bool)
     (FF:num)
     (Ind:CL_ConstantInfo list -> num -> CL_Env -> bool)
     (env:CL_Env)
     (CL_Declaration_thmDecl cv value)
     (env2:CL_Env) <=>
     CL_Semantics_DeclThmRun FF env cv value env2) /\
  ((CL_Semantics_DeclKindRun : num -> (CL_ConstantInfo list -> num -> CL_Env -> bool) -> CL_Env -> CL_Declaration -> CL_Env -> bool)
     (FF:num)
     (Ind:CL_ConstantInfo list -> num -> CL_Env -> bool)
     (env:CL_Env)
     (CL_Declaration_opaqueDecl cv value)
     (env2:CL_Env) <=>
     CL_Semantics_DeclOpaqueRun FF env cv value env2) /\
  ((CL_Semantics_DeclKindRun : num -> (CL_ConstantInfo list -> num -> CL_Env -> bool) -> CL_Env -> CL_Declaration -> CL_Env -> bool)
     (FF:num)
     (Ind:CL_ConstantInfo list -> num -> CL_Env -> bool)
     (env:CL_Env)
     (CL_Declaration_axiomDecl cv)
     (env2:CL_Env) <=>
     CL_Semantics_DeclAxiomRun FF env cv env2) /\
  ((CL_Semantics_DeclKindRun : num -> (CL_ConstantInfo list -> num -> CL_Env -> bool) -> CL_Env -> CL_Declaration -> CL_Env -> bool)
     (FF:num)
     (Ind:CL_ConstantInfo list -> num -> CL_Env -> bool)
     (env:CL_Env)
     (CL_Declaration_indDecl block nP)
     (env2:CL_Env) <=>
     Ind block nP env2) /\
  ((CL_Semantics_DeclKindRun : num -> (CL_ConstantInfo list -> num -> CL_Env -> bool) -> CL_Env -> CL_Declaration -> CL_Env -> bool)
     (FF:num)
     (Ind:CL_ConstantInfo list -> num -> CL_Env -> bool)
     (env:CL_Env)
     (CL_Declaration_quotDecl k cv)
     (env2:CL_Env) <=>
     CL_Semantics_DeclQuotRun env k cv env2)
End

(* Lean: ConLeche.Semantics.DeclRun  Semantics_DeclRun.lean:215 *)
Definition CL_Semantics_DeclRun_def:
  (CL_Semantics_DeclRun : num -> (CL_ConstantInfo list -> num -> CL_Env -> bool) -> CL_Env -> CL_Declaration -> CL_Env -> bool)
    (FF:num)
    (Ind:CL_ConstantInfo list -> num -> CL_Env -> bool)
    (env:CL_Env)
    (d:CL_Declaration)
    (env2:CL_Env) <=>
    CL_basisNamesOk d /\ CL_Semantics_DeclKindRun FF Ind env d env2
End
