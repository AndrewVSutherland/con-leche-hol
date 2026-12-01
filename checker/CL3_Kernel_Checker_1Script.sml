Theory CL3_Kernel_Checker_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_StateC CLT3_Kernel_Basis CLT3_Kernel_Checker
  CLT3_Kernel_CheckerBase CLT3_Kernel_Core CLT3_Kernel_CoreDefs CLT3_Kernel_Env CLT3_Kernel_Error
  CLT3_Kernel_Name CLT3_Kernel_NatOpPinSet CLT3_Kernel_TrustAxioms CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CL_T3TeleS CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL3_Kernel_CheckerBase_1 CL3_Kernel_CoreDefs_1
  CL3_Kernel_TrustAxioms_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.installBasisDecl  Kernel_Checker.lean:24 *)
Definition CL_installBasisDecl_CheckM_def:
  (CL_installBasisDecl_CheckM : CL_Env -> CL_ConstantInfo -> (CL_CheckError, CL_Env) CL_Except) (env:CL_Env)
    (ci:CL_ConstantInfo) =
    let xdo_jp = (\(xr:unit). CL_Except_ok <| consts := (ci :: env.consts) ; tables := env.tables |>) in
    if IS_NONE (CL_Env_findQ env (CL_ConstantInfo_name ci)) then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error
           (CL_CheckError_invalid
              (I (CL_Str "duplicate declaration ") ++ CL_Name_render (CL_ConstantInfo_name ci)))) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_installBasisDecl_CheckCM_def:
  (CL_installBasisDecl_CheckCM : CL_Env -> CL_ConstantInfo -> CL_Cached_CState -> (CL_CheckError, CL_Env # CL_Cached_CState) CL_Except)
    (env:CL_Env)
    (ci:CL_ConstantInfo) =
    let xdo_jp = (\(xr:unit). CL_StateT_pure <| consts := (ci :: env.consts) ; tables := env.tables |>) in
    if IS_NONE (CL_Env_findQ env (CL_ConstantInfo_name ci)) then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (I (CL_Str "duplicate declaration ") ++ CL_Name_render (CL_ConstantInfo_name ci)))) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_installBasisDecl_FueledM_def:
  (CL_installBasisDecl_FueledM : CL_Env -> CL_ConstantInfo -> num -> (CL_CheckError, CL_Env) CL_Except)
    (env:CL_Env)
    (ci:CL_ConstantInfo) =
    let xdo_jp = (\(xr:unit). CL_FueledM_pure <| consts := (ci :: env.consts) ; tables := env.tables |>) in
    if IS_NONE (CL_Env_findQ env (CL_ConstantInfo_name ci)) then
      xdo_jp ()
    else
      CL_FueledM_bind
        (CL_FueledM_throw
           (CL_CheckError_invalid
              (I (CL_Str "duplicate declaration ") ++ CL_Name_render (CL_ConstantInfo_name ci))))
        (\(xr:unit). xdo_jp xr)
End

(* Lean: ConLeche.checkDefnVal  Kernel_Checker.lean:30 *)
Definition CL_checkDefnVal_CheckM_def:
  (CL_checkDefnVal_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_ConstantVal -> CL_Expr -> CL_ReducibilityHint -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (value:CL_Expr)
    (hint:CL_ReducibilityHint) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               let xdo_jp = (\(xr3:unit).
                                        CL_Except_bind (ops.inferType env 0 value) (\(vtype:CL_Expr).
                                        CL_Except_bind (ops.isDefEq env 0 vtype cv.type) (\(r:bool).
                                        let xdo_jp = (\(xr4:unit).
                                                 CL_Except_ok
                                                   <| consts := (CL_ConstantInfo_defnInfo cv value hint ::
                                                                 env.consts) ;
                                                      tables := env.tables |>) in
                                        if r then
                                          xdo_jp ()
                                        else
                                          CL_Except_bind (CL_Except_error
                                               (CL_CheckError_invalid
                                                  (I (CL_Str "type mismatch in definition ") ++
                                                     CL_Name_render cv.name))) (\(xr4:unit).
                                          xdo_jp xr4)))) in
                               if CL_Expr_constsResolve env value then
                                 xdo_jp ()
                               else
                                 CL_Except_bind (CL_Except_error
                                      (CL_unresolvedConstsErrorL (CL_strLitStored env)
                                         (I (CL_Str "value of ") ++ CL_Name_render cv.name)
                                         value)) (\(xr3:unit).
                                 xdo_jp xr3)) in
                      if CL_Expr_allLevelParamsDefined cv.levelParams value then
                        xdo_jp ()
                      else
                        CL_Except_bind (CL_Except_error
                             (CL_CheckError_invalid
                                (I (CL_Str "undeclared universe parameter in value of ") ++
                                   CL_Name_render cv.name))) (\(xr2:unit).
                        xdo_jp xr2)) in
             if CL_Expr_hasFvar value then
               CL_Except_bind (CL_Except_error
                    (CL_CheckError_invalid
                       (I (CL_Str "unexpected free variable in value of ") ++ CL_Name_render cv.name))) (\(xr1:unit).
               xdo_jp xr1)
             else
               xdo_jp ()) in
    if CL_Expr_looseBVarsBounded 0 value then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error
           (CL_CheckError_invalid (I (CL_Str "loose bound variable in value of ") ++ CL_Name_render cv.name))) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_checkDefnVal_FueledM_def:
  (CL_checkDefnVal_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_ConstantVal -> CL_Expr -> CL_ReducibilityHint -> num -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (value:CL_Expr)
    (hint:CL_ReducibilityHint) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               let xdo_jp = (\(xr3:unit).
                                        CL_FueledM_bind (ops.inferType env 0 value)
                                          (\(vtype:CL_Expr).
                                             CL_FueledM_bind (ops.isDefEq env 0 vtype cv.type)
                                               (\(r:bool).
                                                  let xdo_jp = (\(xr4:unit).
                                                           CL_FueledM_pure
                                                             <| consts := (CL_ConstantInfo_defnInfo cv value
                                                                           hint ::
                                                                           env.consts) ;
                                                                tables := env.tables |>) in
                                                  if r then
                                                    xdo_jp ()
                                                  else
                                                    CL_FueledM_bind
                                                      (CL_FueledM_throw
                                                         (CL_CheckError_invalid
                                                            (I (CL_Str "type mismatch in definition ") ++
                                                               CL_Name_render cv.name)))
                                                      (\(xr4:unit). xdo_jp xr4)))) in
                               if CL_Expr_constsResolve env value then
                                 xdo_jp ()
                               else
                                 CL_FueledM_bind
                                   (CL_FueledM_throw
                                      (CL_unresolvedConstsErrorL (CL_strLitStored env)
                                         (I (CL_Str "value of ") ++ CL_Name_render cv.name)
                                         value))
                                   (\(xr3:unit). xdo_jp xr3)) in
                      if CL_Expr_allLevelParamsDefined cv.levelParams value then
                        xdo_jp ()
                      else
                        CL_FueledM_bind
                          (CL_FueledM_throw
                             (CL_CheckError_invalid
                                (I (CL_Str "undeclared universe parameter in value of ") ++
                                   CL_Name_render cv.name)))
                          (\(xr2:unit). xdo_jp xr2)) in
             if CL_Expr_hasFvar value then
               CL_FueledM_bind
                 (CL_FueledM_throw
                    (CL_CheckError_invalid
                       (I (CL_Str "unexpected free variable in value of ") ++ CL_Name_render cv.name)))
                 (\(xr1:unit). xdo_jp xr1)
             else
               xdo_jp ()) in
    if CL_Expr_looseBVarsBounded 0 value then
      xdo_jp ()
    else
      CL_FueledM_bind
        (CL_FueledM_throw
           (CL_CheckError_invalid (I (CL_Str "loose bound variable in value of ") ++ CL_Name_render cv.name)))
        (\(xr:unit). xdo_jp xr)
End

(* Lean: ConLeche.checkThmVal  Kernel_Checker.lean:49 *)
Definition CL_checkThmVal_CheckM_def:
  (CL_checkThmVal_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_ConstantVal -> CL_Expr -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (value:CL_Expr) =
    CL_Except_bind (ops.inferType env 0 cv.type) (\(stype:CL_Expr).
    CL_Except_bind (ops.ensureSort env 0 stype) (\(u:CL_Level).
    CL_Except_bind (CL_liftFueled_CheckM (CL_Str "level comparison") (CL_Level_isEquiv u CL_Level_zero)) (\(r:bool).
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               let jv = value in
                               let xdo_jp = (\(xr3:unit).
                                        let xdo_jp = (\(xr4:unit).
                                                 CL_Except_bind (ops.inferType env 0 jv) (\(vtype:CL_Expr).
                                                 CL_Except_bind (ops.isDefEq env 0 vtype cv.type) (\(r1:bool).
                                                 let xdo_jp = (\(xr5:unit).
                                                          CL_Except_ok
                                                            <| consts := (CL_ConstantInfo_thmInfo cv ::
                                                                          env.consts) ;
                                                               tables := env.tables |>) in
                                                 if r1 then
                                                   xdo_jp ()
                                                 else
                                                   CL_Except_bind (CL_Except_error
                                                        (CL_CheckError_invalid
                                                           (I (CL_Str "type mismatch in theorem ") ++
                                                              CL_Name_render cv.name))) (\(xr5:unit).
                                                   xdo_jp xr5)))) in
                                        if CL_Expr_constsResolve env jv then
                                          xdo_jp ()
                                        else
                                          CL_Except_bind (CL_Except_error
                                               (CL_unresolvedConstsErrorL (CL_strLitStored env)
                                                  (I (CL_Str "value of ") ++ CL_Name_render cv.name)
                                                  jv)) (\(xr4:unit).
                                          xdo_jp xr4)) in
                               if CL_Expr_allLevelParamsDefined cv.levelParams jv then
                                 xdo_jp ()
                               else
                                 CL_Except_bind (CL_Except_error
                                      (CL_CheckError_invalid
                                         (I (CL_Str "undeclared universe parameter in value of ") ++
                                            CL_Name_render cv.name))) (\(xr3:unit).
                                 xdo_jp xr3)) in
                      if CL_Expr_hasFvar value then
                        CL_Except_bind (CL_Except_error
                             (CL_CheckError_invalid
                                (I (CL_Str "unexpected free variable in value of ") ++
                                   CL_Name_render cv.name))) (\(xr2:unit).
                        xdo_jp xr2)
                      else
                        xdo_jp ()) in
             if CL_Expr_looseBVarsBounded 0 value then
               xdo_jp ()
             else
               CL_Except_bind (CL_Except_error
                    (CL_CheckError_invalid
                       (I (CL_Str "loose bound variable in value of ") ++ CL_Name_render cv.name))) (\(xr1:unit).
               xdo_jp xr1)) in
    if r then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error
           (CL_CheckError_invalid
              (I (CL_Str "type of theorem ") ++ CL_Name_render cv.name ++
                 I (CL_Str " is not a proposition")))) (\(xr:unit).
      xdo_jp xr))))
End

Definition CL_checkThmVal_FueledM_def:
  (CL_checkThmVal_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_ConstantVal -> CL_Expr -> num -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (value:CL_Expr) =
    CL_FueledM_bind (ops.inferType env 0 cv.type)
      (\(stype:CL_Expr).
         CL_FueledM_bind (ops.ensureSort env 0 stype)
           (\(u:CL_Level).
              CL_FueledM_bind
                (CL_liftFueled_FueledM (CL_Str "level comparison") (CL_Level_isEquiv u CL_Level_zero))
                (\(r:bool).
                   let xdo_jp = (\(xr:unit).
                            let xdo_jp = (\(xr1:unit).
                                     let xdo_jp = (\(xr2:unit).
                                              let jv = value in
                                              let xdo_jp = (\(xr3:unit).
                                                       let xdo_jp = (\(xr4:unit).
                                                                CL_FueledM_bind (ops.inferType env 0 jv)
                                                                  (\(vtype:CL_Expr).
                                                                     CL_FueledM_bind
                                                                       (ops.isDefEq env 0 vtype cv.type)
                                                                       (\(r1:bool).
                                                                          let xdo_jp = (\(xr5:unit).
                                                                                   CL_FueledM_pure
                                                                                     <| consts := (CL_ConstantInfo_thmInfo
                                                                                                   cv ::
                                                                                                   env.consts) ;
                                                                                        tables := env.tables |>) in
                                                                          if r1 then
                                                                            xdo_jp ()
                                                                          else
                                                                            CL_FueledM_bind
                                                                              (CL_FueledM_throw
                                                                                 (CL_CheckError_invalid
                                                                                    (I
                                                                                       (CL_Str
                                                                                          "type mismatch in theorem ") ++
                                                                                       CL_Name_render
                                                                                         cv.name)))
                                                                              (\(xr5:unit). xdo_jp xr5)))) in
                                                       if CL_Expr_constsResolve env jv then
                                                         xdo_jp ()
                                                       else
                                                         CL_FueledM_bind
                                                           (CL_FueledM_throw
                                                              (CL_unresolvedConstsErrorL
                                                                 (CL_strLitStored env)
                                                                 (I (CL_Str "value of ") ++
                                                                    CL_Name_render cv.name)
                                                                 jv))
                                                           (\(xr4:unit). xdo_jp xr4)) in
                                              if CL_Expr_allLevelParamsDefined cv.levelParams jv then
                                                xdo_jp ()
                                              else
                                                CL_FueledM_bind
                                                  (CL_FueledM_throw
                                                     (CL_CheckError_invalid
                                                        (I
                                                           (CL_Str
                                                              "undeclared universe parameter in value of ") ++
                                                           CL_Name_render cv.name)))
                                                  (\(xr3:unit). xdo_jp xr3)) in
                                     if CL_Expr_hasFvar value then
                                       CL_FueledM_bind
                                         (CL_FueledM_throw
                                            (CL_CheckError_invalid
                                               (I (CL_Str "unexpected free variable in value of ") ++
                                                  CL_Name_render cv.name)))
                                         (\(xr2:unit). xdo_jp xr2)
                                     else
                                       xdo_jp ()) in
                            if CL_Expr_looseBVarsBounded 0 value then
                              xdo_jp ()
                            else
                              CL_FueledM_bind
                                (CL_FueledM_throw
                                   (CL_CheckError_invalid
                                      (I (CL_Str "loose bound variable in value of ") ++
                                         CL_Name_render cv.name)))
                                (\(xr1:unit). xdo_jp xr1)) in
                   if r then
                     xdo_jp ()
                   else
                     CL_FueledM_bind
                       (CL_FueledM_throw
                          (CL_CheckError_invalid
                             (I (CL_Str "type of theorem ") ++ CL_Name_render cv.name ++
                                I (CL_Str " is not a proposition"))))
                       (\(xr:unit). xdo_jp xr))))
End

(* Lean: ConLeche.checkOpaqueVal  Kernel_Checker.lean:80 *)
Definition CL_checkOpaqueVal_CheckM_def:
  (CL_checkOpaqueVal_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_ConstantVal -> CL_Expr -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (value:CL_Expr) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               let xdo_jp = (\(xr3:unit).
                                        CL_Except_bind (ops.inferType env 0 value) (\(vtype:CL_Expr).
                                        CL_Except_bind (ops.isDefEq env 0 vtype cv.type) (\(r:bool).
                                        let xdo_jp = (\(xr4:unit).
                                                 CL_Except_ok
                                                   <| consts := (CL_ConstantInfo_axiomInfo cv :: env.consts) ;
                                                      tables := env.tables |>) in
                                        if r then
                                          xdo_jp ()
                                        else
                                          CL_Except_bind (CL_Except_error
                                               (CL_CheckError_invalid
                                                  (I (CL_Str "type mismatch in opaque ") ++
                                                     CL_Name_render cv.name))) (\(xr4:unit).
                                          xdo_jp xr4)))) in
                               if CL_Expr_constsResolve env value then
                                 xdo_jp ()
                               else
                                 CL_Except_bind (CL_Except_error
                                      (CL_unresolvedConstsErrorL (CL_strLitStored env)
                                         (I (CL_Str "value of ") ++ CL_Name_render cv.name)
                                         value)) (\(xr3:unit).
                                 xdo_jp xr3)) in
                      if CL_Expr_allLevelParamsDefined cv.levelParams value then
                        xdo_jp ()
                      else
                        CL_Except_bind (CL_Except_error
                             (CL_CheckError_invalid
                                (I (CL_Str "undeclared universe parameter in value of ") ++
                                   CL_Name_render cv.name))) (\(xr2:unit).
                        xdo_jp xr2)) in
             if CL_Expr_hasFvar value then
               CL_Except_bind (CL_Except_error
                    (CL_CheckError_invalid
                       (I (CL_Str "unexpected free variable in value of ") ++ CL_Name_render cv.name))) (\(xr1:unit).
               xdo_jp xr1)
             else
               xdo_jp ()) in
    if CL_Expr_looseBVarsBounded 0 value then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error
           (CL_CheckError_invalid (I (CL_Str "loose bound variable in value of ") ++ CL_Name_render cv.name))) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_checkOpaqueVal_FueledM_def:
  (CL_checkOpaqueVal_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_ConstantVal -> CL_Expr -> num -> (CL_CheckError, CL_Env) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (value:CL_Expr) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               let xdo_jp = (\(xr3:unit).
                                        CL_FueledM_bind (ops.inferType env 0 value)
                                          (\(vtype:CL_Expr).
                                             CL_FueledM_bind (ops.isDefEq env 0 vtype cv.type)
                                               (\(r:bool).
                                                  let xdo_jp = (\(xr4:unit).
                                                           CL_FueledM_pure
                                                             <| consts := (CL_ConstantInfo_axiomInfo cv ::
                                                                           env.consts) ;
                                                                tables := env.tables |>) in
                                                  if r then
                                                    xdo_jp ()
                                                  else
                                                    CL_FueledM_bind
                                                      (CL_FueledM_throw
                                                         (CL_CheckError_invalid
                                                            (I (CL_Str "type mismatch in opaque ") ++
                                                               CL_Name_render cv.name)))
                                                      (\(xr4:unit). xdo_jp xr4)))) in
                               if CL_Expr_constsResolve env value then
                                 xdo_jp ()
                               else
                                 CL_FueledM_bind
                                   (CL_FueledM_throw
                                      (CL_unresolvedConstsErrorL (CL_strLitStored env)
                                         (I (CL_Str "value of ") ++ CL_Name_render cv.name)
                                         value))
                                   (\(xr3:unit). xdo_jp xr3)) in
                      if CL_Expr_allLevelParamsDefined cv.levelParams value then
                        xdo_jp ()
                      else
                        CL_FueledM_bind
                          (CL_FueledM_throw
                             (CL_CheckError_invalid
                                (I (CL_Str "undeclared universe parameter in value of ") ++
                                   CL_Name_render cv.name)))
                          (\(xr2:unit). xdo_jp xr2)) in
             if CL_Expr_hasFvar value then
               CL_FueledM_bind
                 (CL_FueledM_throw
                    (CL_CheckError_invalid
                       (I (CL_Str "unexpected free variable in value of ") ++ CL_Name_render cv.name)))
                 (\(xr1:unit). xdo_jp xr1)
             else
               xdo_jp ()) in
    if CL_Expr_looseBVarsBounded 0 value then
      xdo_jp ()
    else
      CL_FueledM_bind
        (CL_FueledM_throw
           (CL_CheckError_invalid (I (CL_Str "loose bound variable in value of ") ++ CL_Name_render cv.name)))
        (\(xr:unit). xdo_jp xr)
End

(* Lean: ConLeche.typePinStored  Kernel_Checker.lean:153 *)
Definition CL_typePinStored_def:
  (CL_typePinStored : CL_Env -> CL_Name -> CL_Expr) (env:CL_Env) (n:CL_Name) =
    case CL_Env_findQ env n of
      SOME (ci:CL_ConstantInfo) => (CL_ConstantInfo_toConstantVal ci).type
    | NONE => CL_Expr_sort CL_Level_zero
End

(* Lean: ConLeche.divModCertGuard  Kernel_Checker.lean:257 *)
Definition CL_divModCertGuard_def:
  (CL_divModCertGuard : CL_Env -> CL_Name -> CL_Expr -> CL_Expr list -> CL_Expr -> CL_Expr -> bool)
    (env:CL_Env)
    (c:CL_Name)
    (annVal:CL_Expr)
    (hyps:CL_Expr list)
    (eqE:CL_Expr)
    (proof:CL_Expr) <=>
    ((((CL_Expr_looseBVarsBounded 0 (CL_Expr_substConstAll c annVal proof) /\
        ~CL_Expr_hasFvar (CL_Expr_substConstAll c annVal proof)) /\
       CL_Expr_allLevelParamsDefined [] (CL_Expr_substConstAll c annVal proof)) /\
      CL_Expr_constsResolve env (CL_Expr_substConstAll c annVal proof)) /\
     EVERY (\(h:CL_Expr). CL_Expr_constsResolve env h) (MAP (CL_Expr_substConst0 c annVal) hyps)) /\
    CL_Expr_constsResolve env (CL_Expr_substConst0 c annVal eqE)
End

(* Lean: ConLeche.checkDivModCerts  Kernel_Checker.lean:270 *)
Definition CL_checkDivModCerts_CheckM_def:
  (CL_checkDivModCerts_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_Name -> CL_Expr -> (CL_Expr list # CL_Expr) list -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (c:CL_Name)
    (annVal:CL_Expr)
    []
    [] =
    CL_Except_ok T /\
  (CL_checkDivModCerts_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_Name -> CL_Expr -> (CL_Expr list # CL_Expr) list -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (c:CL_Name)
    (annVal:CL_Expr)
    (((hyps:CL_Expr list), (eqE:CL_Expr)) :: (srest:(CL_Expr list # CL_Expr) list))
    ((proof:CL_Expr) :: (prest:CL_Expr list)) =
    (if CL_divModCertGuard env c annVal hyps eqE proof then
       let appliedA = CL_divModCertApplied (CL_Expr_substConstAll c annVal proof)
               (MAP (CL_Expr_substConst0 c annVal) hyps) in
       CL_Except_bind (ops.inferType env 4 appliedA) (\(tp:CL_Expr).
       CL_Except_bind (ops.isDefEq env 4 tp (CL_Expr_substConst0 c annVal eqE)) (\(r:bool).
       if r then CL_checkDivModCerts_CheckM ops env c annVal srest prest else CL_Except_ok F))
     else
       CL_Except_ok F) /\
  (CL_checkDivModCerts_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_Name -> CL_Expr -> (CL_Expr list # CL_Expr) list -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (c:CL_Name)
    (annVal:CL_Expr)
    _
    _ =
    CL_Except_ok F
End

Definition CL_checkDivModCerts_CheckCM_def:
  (CL_checkDivModCerts_CheckCM : CL_CheckerOps -> CL_Env -> CL_Name -> CL_Expr -> (CL_Expr list # CL_Expr) list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (c:CL_Name)
    (annVal:CL_Expr)
    []
    [] =
    CL_StateT_pure T /\
  (CL_checkDivModCerts_CheckCM : CL_CheckerOps -> CL_Env -> CL_Name -> CL_Expr -> (CL_Expr list # CL_Expr) list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (c:CL_Name)
    (annVal:CL_Expr)
    (((hyps:CL_Expr list), (eqE:CL_Expr)) :: (srest:(CL_Expr list # CL_Expr) list))
    ((proof:CL_Expr) :: (prest:CL_Expr list)) =
    (if CL_divModCertGuard env c annVal hyps eqE proof then
       let appliedA = CL_divModCertApplied (CL_Expr_substConstAll c annVal proof)
               (MAP (CL_Expr_substConst0 c annVal) hyps) in
       CL_StateT_bind (ops.inferType env 4 appliedA) (\(tp:CL_Expr).
       CL_StateT_bind (ops.isDefEq env 4 tp (CL_Expr_substConst0 c annVal eqE)) (\(r:bool).
       if r then CL_checkDivModCerts_CheckCM ops env c annVal srest prest else CL_StateT_pure F))
     else
       CL_StateT_pure F) /\
  (CL_checkDivModCerts_CheckCM : CL_CheckerOps -> CL_Env -> CL_Name -> CL_Expr -> (CL_Expr list # CL_Expr) list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (c:CL_Name)
    (annVal:CL_Expr)
    _
    _ =
    CL_StateT_pure F
End

Definition CL_checkDivModCerts_FueledM_def:
  (CL_checkDivModCerts_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_Name -> CL_Expr -> (CL_Expr list # CL_Expr) list -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (c:CL_Name)
    (annVal:CL_Expr)
    []
    [] =
    CL_FueledM_pure T /\
  (CL_checkDivModCerts_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_Name -> CL_Expr -> (CL_Expr list # CL_Expr) list -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (c:CL_Name)
    (annVal:CL_Expr)
    (((hyps:CL_Expr list), (eqE:CL_Expr)) :: (srest:(CL_Expr list # CL_Expr) list))
    ((proof:CL_Expr) :: (prest:CL_Expr list)) =
    (if CL_divModCertGuard env c annVal hyps eqE proof then
       let appliedA = CL_divModCertApplied (CL_Expr_substConstAll c annVal proof)
               (MAP (CL_Expr_substConst0 c annVal) hyps) in
       CL_FueledM_bind (ops.inferType env 4 appliedA)
         (\(tp:CL_Expr).
            CL_FueledM_bind (ops.isDefEq env 4 tp (CL_Expr_substConst0 c annVal eqE))
              (\(r:bool).
                 if r then CL_checkDivModCerts_FueledM ops env c annVal srest prest else CL_FueledM_pure F))
     else
       CL_FueledM_pure F) /\
  (CL_checkDivModCerts_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_Name -> CL_Expr -> (CL_Expr list # CL_Expr) list -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (c:CL_Name)
    (annVal:CL_Expr)
    _
    _ =
    CL_FueledM_pure F
End

(* Lean: ConLeche.divModEnvGuard  Kernel_Checker.lean:295 *)
Definition CL_divModEnvGuard_def:
  (CL_divModEnvGuard : CL_Env -> CL_Name -> bool) (env2:CL_Env) (c:CL_Name) <=>
    (((CL_natOpGuard env2 c /\ CL_natOpStoredOk env2 c) /\ IS_SOME (CL_Env_findQ env2 CL_eqName)) /\
     (case CL_Env_findQ env2 CL_boolTrueName of
        SOME (ci:CL_ConstantInfo) => (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_const CL_boolName []
      | NONE => F)) /\
    (case CL_Env_findQ env2 CL_boolFalseName of
       SOME (ci:CL_ConstantInfo) => (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_const CL_boolName []
     | NONE => F)
End

(* Lean: ConLeche.divModPinGuard  Kernel_Checker.lean:310 *)
Definition CL_divModPinGuard_def:
  (CL_divModPinGuard : CL_NatOpPinSet -> CL_Env -> CL_Name -> bool) (ps:CL_NatOpPinSet) (env:CL_Env)
    (c:CL_Name) <=>
    (((CL_Expr_looseBVarsBounded 0 (CL_divModDeclPin ps c) /\ ~CL_Expr_hasFvar (CL_divModDeclPin ps c)) /\
      CL_Expr_allLevelParamsDefined [] (CL_divModDeclPin ps c)) /\
     CL_Expr_constsResolve env (CL_divModDeclPin ps c)) /\
    EVERY
      (\(p:CL_Name # CL_Expr).
         (((IS_SOME (CL_Env_findQ env (FST p)) /\ ~CL_Expr_hasFvar (CL_typePinStored env (FST p))) /\
           CL_Expr_looseBVarsBounded 0 (SND p)) /\
          ~CL_Expr_hasFvar (SND p)) /\
         CL_Expr_constsResolve env (SND p))
      (CL_divModTypePins ps c)
End

(* Lean: ConLeche.divModCertsGuard  Kernel_Checker.lean:322 *)
Definition CL_divModCertsGuard_def:
  (CL_divModCertsGuard : CL_NatOpPinSet -> CL_Env -> CL_Name -> CL_Expr -> bool) (ps:CL_NatOpPinSet)
    (env:CL_Env)
    (c:CL_Name)
    (annVal:CL_Expr) <=>
    EVERY
      (\(p:(CL_Expr list # CL_Expr) # CL_Expr).
         CL_divModCertGuard env c annVal (FST (FST p)) (SND (FST p)) (SND p))
      (ZIP (CL_divModCertStmts c, CL_divModCertProofs ps c))
End

(* Lean: ConLeche.checkTypePins  Kernel_Checker.lean:331 *)
Definition CL_checkTypePins_CheckM_def:
  (CL_checkTypePins_CheckM : CL_CheckerOps_CheckM -> CL_Env -> (CL_Name # CL_Expr) list -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    [] =
    CL_Except_ok T /\
  (CL_checkTypePins_CheckM : CL_CheckerOps_CheckM -> CL_Env -> (CL_Name # CL_Expr) list -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    ((p:CL_Name # CL_Expr) :: (rest:(CL_Name # CL_Expr) list)) =
    CL_Except_bind (ops.isDefEq env 0 (CL_typePinStored env (FST p)) (SND p)) (\(r:bool).
    if r then CL_checkTypePins_CheckM ops env rest else CL_Except_ok F)
End

Definition CL_checkTypePins_CheckCM_def:
  (CL_checkTypePins_CheckCM : CL_CheckerOps -> CL_Env -> (CL_Name # CL_Expr) list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    [] =
    CL_StateT_pure T /\
  (CL_checkTypePins_CheckCM : CL_CheckerOps -> CL_Env -> (CL_Name # CL_Expr) list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    ((p:CL_Name # CL_Expr) :: (rest:(CL_Name # CL_Expr) list)) =
    CL_StateT_bind (ops.isDefEq env 0 (CL_typePinStored env (FST p)) (SND p)) (\(r:bool).
    if r then CL_checkTypePins_CheckCM ops env rest else CL_StateT_pure F)
End

Definition CL_checkTypePins_FueledM_def:
  (CL_checkTypePins_FueledM : CL_CheckerOps_FueledM -> CL_Env -> (CL_Name # CL_Expr) list -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    [] =
    CL_FueledM_pure T /\
  (CL_checkTypePins_FueledM : CL_CheckerOps_FueledM -> CL_Env -> (CL_Name # CL_Expr) list -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    ((p:CL_Name # CL_Expr) :: (rest:(CL_Name # CL_Expr) list)) =
    CL_FueledM_bind (ops.isDefEq env 0 (CL_typePinStored env (FST p)) (SND p))
      (\(r:bool). if r then CL_checkTypePins_FueledM ops env rest else CL_FueledM_pure F)
End

(* Lean: ConLeche.checkDivModPinAt  Kernel_Checker.lean:341 *)
Definition CL_checkDivModPinAt_CheckM_def:
  (CL_checkDivModPinAt_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_Name -> CL_Expr -> CL_NatOpPinSet -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (c:CL_Name)
    (value':CL_Expr)
    (ps:CL_NatOpPinSet) =
    CL_Except_bind (CL_checkTypePins_CheckM ops env (CL_divModTypePins ps c)) (\(r:bool).
    if r then
      let pinA = CL_divModDeclPin ps c in
      CL_Except_bind (ops.isDefEq env 0 value' pinA) (\(okPin:bool).
      if okPin then
        CL_checkDivModCerts_CheckM ops env c value' (CL_divModCertStmts c) (CL_divModCertProofs ps c)
      else
        CL_Except_ok F)
    else
      CL_Except_ok F)
End

Definition CL_checkDivModPinAt_CheckCM_def:
  (CL_checkDivModPinAt_CheckCM : CL_CheckerOps -> CL_Env -> CL_Name -> CL_Expr -> CL_NatOpPinSet -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (c:CL_Name)
    (value':CL_Expr)
    (ps:CL_NatOpPinSet) =
    CL_StateT_bind (CL_checkTypePins_CheckCM ops env (CL_divModTypePins ps c)) (\(r:bool).
    if r then
      let pinA = CL_divModDeclPin ps c in
      CL_StateT_bind (ops.isDefEq env 0 value' pinA) (\(okPin:bool).
      if okPin then
        CL_checkDivModCerts_CheckCM ops env c value' (CL_divModCertStmts c) (CL_divModCertProofs ps c)
      else
        CL_StateT_pure F)
    else
      CL_StateT_pure F)
End

Definition CL_checkDivModPinAt_FueledM_def:
  (CL_checkDivModPinAt_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_Name -> CL_Expr -> CL_NatOpPinSet -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (c:CL_Name)
    (value':CL_Expr)
    (ps:CL_NatOpPinSet) =
    CL_FueledM_bind (CL_checkTypePins_FueledM ops env (CL_divModTypePins ps c))
      (\(r:bool).
         if r then
           let pinA = CL_divModDeclPin ps c in
           CL_FueledM_bind (ops.isDefEq env 0 value' pinA)
             (\(okPin:bool).
                if okPin then
                  CL_checkDivModCerts_FueledM ops env c value' (CL_divModCertStmts c)
                    (CL_divModCertProofs ps c)
                else
                  CL_FueledM_pure F)
         else
           CL_FueledM_pure F)
End

(* Lean: ConLeche.checkDivModPinLoop  Kernel_Checker.lean:376 *)
Definition CL_checkDivModPinLoop_CheckM_def:
  (CL_checkDivModPinLoop_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_Name -> CL_Expr -> CL_NatOpPinSet list -> CL_String list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (c:CL_Name)
    (value':CL_Expr)
    []
    (tried:CL_String list) =
    CL_Except_error
      (CL_CheckError_notImplemented
         (I (CL_Str "unsupported Nat.div/mod spelling (") ++ CL_Name_render c ++
            I
              [CL_Char_ofNat 58;
               CL_Char_ofNat 32;
               CL_Char_ofNat 110;
               CL_Char_ofNat 111;
               CL_Char_ofNat 32;
               CL_Char_ofNat 112;
               CL_Char_ofNat 105;
               CL_Char_ofNat 110;
               CL_Char_ofNat 32;
               CL_Char_ofNat 118;
               CL_Char_ofNat 97;
               CL_Char_ofNat 114;
               CL_Char_ofNat 105;
               CL_Char_ofNat 97;
               CL_Char_ofNat 110;
               CL_Char_ofNat 116;
               CL_Char_ofNat 32;
               CL_Char_ofNat 109;
               CL_Char_ofNat 97;
               CL_Char_ofNat 116;
               CL_Char_ofNat 99;
               CL_Char_ofNat 104;
               CL_Char_ofNat 101;
               CL_Char_ofNat 100;
               CL_Char_ofNat 32;
               CL_Char_ofNat 8212;
               CL_Char_ofNat 32] ++
            I (CL_String_intercalate (CL_Str "; ") tried) ++
            I (CL_Str ")"))) /\
  (CL_checkDivModPinLoop_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_Name -> CL_Expr -> CL_NatOpPinSet list -> CL_String list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (c:CL_Name)
    (value':CL_Expr)
    ((ps:CL_NatOpPinSet) :: (rest:CL_NatOpPinSet list))
    (tried:CL_String list) =
    (if CL_divModPinGuard ps env c /\ CL_divModCertsGuard ps env c value' then
       CL_Except_bind (CL_checkDivModPinAt_CheckM ops env c value' ps) (\(r:bool).
       if r then
         CL_Except_ok ()
       else
         CL_checkDivModPinLoop_CheckM ops env c value' rest (tried ++ [CL_divModAttemptReason ps]))
     else
       CL_checkDivModPinLoop_CheckM ops env c value' rest
         (tried ++ [I ps.toolchain ++ I (CL_Str ": pin or certificate ground constants absent")]))
End

Definition CL_checkDivModPinLoop_CheckCM_def:
  (CL_checkDivModPinLoop_CheckCM : CL_CheckerOps -> CL_Env -> CL_Name -> CL_Expr -> CL_NatOpPinSet list -> CL_String list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (c:CL_Name)
    (value':CL_Expr)
    []
    (tried:CL_String list) =
    CL_StateT_throw
      (CL_CheckError_notImplemented
         (I (CL_Str "unsupported Nat.div/mod spelling (") ++ CL_Name_render c ++
            I
              [CL_Char_ofNat 58;
               CL_Char_ofNat 32;
               CL_Char_ofNat 110;
               CL_Char_ofNat 111;
               CL_Char_ofNat 32;
               CL_Char_ofNat 112;
               CL_Char_ofNat 105;
               CL_Char_ofNat 110;
               CL_Char_ofNat 32;
               CL_Char_ofNat 118;
               CL_Char_ofNat 97;
               CL_Char_ofNat 114;
               CL_Char_ofNat 105;
               CL_Char_ofNat 97;
               CL_Char_ofNat 110;
               CL_Char_ofNat 116;
               CL_Char_ofNat 32;
               CL_Char_ofNat 109;
               CL_Char_ofNat 97;
               CL_Char_ofNat 116;
               CL_Char_ofNat 99;
               CL_Char_ofNat 104;
               CL_Char_ofNat 101;
               CL_Char_ofNat 100;
               CL_Char_ofNat 32;
               CL_Char_ofNat 8212;
               CL_Char_ofNat 32] ++
            I (CL_String_intercalate (CL_Str "; ") tried) ++
            I (CL_Str ")"))) /\
  (CL_checkDivModPinLoop_CheckCM : CL_CheckerOps -> CL_Env -> CL_Name -> CL_Expr -> CL_NatOpPinSet list -> CL_String list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (c:CL_Name)
    (value':CL_Expr)
    ((ps:CL_NatOpPinSet) :: (rest:CL_NatOpPinSet list))
    (tried:CL_String list) =
    (if CL_divModPinGuard ps env c /\ CL_divModCertsGuard ps env c value' then
       CL_StateT_bind (CL_checkDivModPinAt_CheckCM ops env c value' ps) (\(r:bool).
       if r then
         CL_StateT_pure ()
       else
         CL_checkDivModPinLoop_CheckCM ops env c value' rest (tried ++ [CL_divModAttemptReason ps]))
     else
       CL_checkDivModPinLoop_CheckCM ops env c value' rest
         (tried ++ [I ps.toolchain ++ I (CL_Str ": pin or certificate ground constants absent")]))
End

Definition CL_checkDivModPinLoop_FueledM_def:
  (CL_checkDivModPinLoop_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_Name -> CL_Expr -> CL_NatOpPinSet list -> CL_String list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (c:CL_Name)
    (value':CL_Expr)
    []
    (tried:CL_String list) =
    CL_FueledM_throw
      (CL_CheckError_notImplemented
         (I (CL_Str "unsupported Nat.div/mod spelling (") ++ CL_Name_render c ++
            I
              [CL_Char_ofNat 58;
               CL_Char_ofNat 32;
               CL_Char_ofNat 110;
               CL_Char_ofNat 111;
               CL_Char_ofNat 32;
               CL_Char_ofNat 112;
               CL_Char_ofNat 105;
               CL_Char_ofNat 110;
               CL_Char_ofNat 32;
               CL_Char_ofNat 118;
               CL_Char_ofNat 97;
               CL_Char_ofNat 114;
               CL_Char_ofNat 105;
               CL_Char_ofNat 97;
               CL_Char_ofNat 110;
               CL_Char_ofNat 116;
               CL_Char_ofNat 32;
               CL_Char_ofNat 109;
               CL_Char_ofNat 97;
               CL_Char_ofNat 116;
               CL_Char_ofNat 99;
               CL_Char_ofNat 104;
               CL_Char_ofNat 101;
               CL_Char_ofNat 100;
               CL_Char_ofNat 32;
               CL_Char_ofNat 8212;
               CL_Char_ofNat 32] ++
            I (CL_String_intercalate (CL_Str "; ") tried) ++
            I (CL_Str ")"))) /\
  (CL_checkDivModPinLoop_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_Name -> CL_Expr -> CL_NatOpPinSet list -> CL_String list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (c:CL_Name)
    (value':CL_Expr)
    ((ps:CL_NatOpPinSet) :: (rest:CL_NatOpPinSet list))
    (tried:CL_String list) =
    (if CL_divModPinGuard ps env c /\ CL_divModCertsGuard ps env c value' then
       CL_FueledM_bind (CL_checkDivModPinAt_FueledM ops env c value' ps)
         (\(r:bool).
            if r then
              CL_FueledM_pure ()
            else
              CL_checkDivModPinLoop_FueledM ops env c value' rest (tried ++ [CL_divModAttemptReason ps]))
     else
       CL_checkDivModPinLoop_FueledM ops env c value' rest
         (tried ++ [I ps.toolchain ++ I (CL_Str ": pin or certificate ground constants absent")]))
End

(* Lean: ConLeche.checkDivModPin  Kernel_Checker.lean:398 *)
Definition CL_checkDivModPin_CheckM_def:
  (CL_checkDivModPin_CheckM : CL_CheckerOps_CheckM -> CL_NatOpPinSet list -> CL_Env -> CL_Env -> CL_Name -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (pins:CL_NatOpPinSet list)
    (env:CL_Env)
    (env2:CL_Env)
    (c:CL_Name) =
    if CL_divModEnvGuard env2 c then
      case CL_Env_findQ env2 c of
        SOME (CL_ConstantInfo_defnInfo _ value' _) => CL_checkDivModPinLoop_CheckM ops env c value' pins []
      | _ =>
            CL_Except_error
              (CL_CheckError_internal
                 (I (CL_Str "Nat.div/mod operation not stored (") ++ CL_Name_render c ++ I (CL_Str ")")))
    else
      CL_Except_error
        (CL_CheckError_notImplemented
           (I (CL_Str "unsupported Nat.div/mod environment (") ++ CL_Name_render c ++ I (CL_Str ")")))
End

Definition CL_checkDivModPin_CheckCM_def:
  (CL_checkDivModPin_CheckCM : CL_CheckerOps -> CL_NatOpPinSet list -> CL_Env -> CL_Env -> CL_Name -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (pins:CL_NatOpPinSet list)
    (env:CL_Env)
    (env2:CL_Env)
    (c:CL_Name) =
    if CL_divModEnvGuard env2 c then
      case CL_Env_findQ env2 c of
        SOME (CL_ConstantInfo_defnInfo _ value' _) => CL_checkDivModPinLoop_CheckCM ops env c value' pins []
      | _ =>
            CL_StateT_throw
              (CL_CheckError_internal
                 (I (CL_Str "Nat.div/mod operation not stored (") ++ CL_Name_render c ++ I (CL_Str ")")))
    else
      CL_StateT_throw
        (CL_CheckError_notImplemented
           (I (CL_Str "unsupported Nat.div/mod environment (") ++ CL_Name_render c ++ I (CL_Str ")")))
End

Definition CL_checkDivModPin_FueledM_def:
  (CL_checkDivModPin_FueledM : CL_CheckerOps_FueledM -> CL_NatOpPinSet list -> CL_Env -> CL_Env -> CL_Name -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (pins:CL_NatOpPinSet list)
    (env:CL_Env)
    (env2:CL_Env)
    (c:CL_Name) =
    if CL_divModEnvGuard env2 c then
      case CL_Env_findQ env2 c of
        SOME (CL_ConstantInfo_defnInfo _ value' _) => CL_checkDivModPinLoop_FueledM ops env c value' pins []
      | _ =>
            CL_FueledM_throw
              (CL_CheckError_internal
                 (I (CL_Str "Nat.div/mod operation not stored (") ++ CL_Name_render c ++ I (CL_Str ")")))
    else
      CL_FueledM_throw
        (CL_CheckError_notImplemented
           (I (CL_Str "unsupported Nat.div/mod environment (") ++ CL_Name_render c ++ I (CL_Str ")")))
End

(* Lean: ConLeche.checkReducePin  Kernel_Checker.lean:426 *)
Definition CL_checkReducePin_CheckM_def:
  (CL_checkReducePin_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_Env -> CL_Name -> CL_Expr -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (env2:CL_Env)
    (c:CL_Name)
    (value:CL_Expr) =
    if CL_reduceStoredOk env2 c /\ CL_reduceElemOk env c then
      if CL_reducePinGuard env c then
        let valA = value in
        let pinA = CL_reduceDeclPin c in
        CL_Except_bind (ops.isDefEq env 0 valA pinA) (\(okPin:bool).
        if okPin then
          let x = CL_reduceCertVar c in
          CL_Except_bind (ops.isDefEq env 1 (CL_Expr_app valA x) x) (\(ok:bool).
          if ok then
            CL_Except_ok ()
          else
            CL_Except_error
              (CL_CheckError_internal
                 (I (CL_Str "pinned compiler-trust opaque is not the identity (") ++ CL_Name_render c ++
                    I (CL_Str ")"))))
        else
          CL_Except_error
            (CL_CheckError_notImplemented
               (I (CL_Str "unsupported compiler-trust opaque spelling (") ++ CL_Name_render c ++
                  I (CL_Str ")"))))
      else
        CL_Except_error
          (CL_CheckError_notImplemented
             (I (CL_Str "unsupported compiler-trust opaque spelling (") ++ CL_Name_render c ++
                I (CL_Str ": pin ground constants absent)")))
    else
      CL_Except_error
        (CL_CheckError_notImplemented
           (I (CL_Str "unsupported compiler-trust opaque declaration (") ++ CL_Name_render c ++
              I (CL_Str ")")))
End

Definition CL_checkReducePin_CheckCM_def:
  (CL_checkReducePin_CheckCM : CL_CheckerOps -> CL_Env -> CL_Env -> CL_Name -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (env2:CL_Env)
    (c:CL_Name)
    (value:CL_Expr) =
    if CL_reduceStoredOk env2 c /\ CL_reduceElemOk env c then
      if CL_reducePinGuard env c then
        let valA = value in
        let pinA = CL_reduceDeclPin c in
        CL_StateT_bind (ops.isDefEq env 0 valA pinA) (\(okPin:bool).
        if okPin then
          let x = CL_reduceCertVar c in
          CL_StateT_bind (ops.isDefEq env 1 (CL_Expr_app valA x) x) (\(ok:bool).
          if ok then
            CL_StateT_pure ()
          else
            CL_StateT_throw
              (CL_CheckError_internal
                 (I (CL_Str "pinned compiler-trust opaque is not the identity (") ++ CL_Name_render c ++
                    I (CL_Str ")"))))
        else
          CL_StateT_throw
            (CL_CheckError_notImplemented
               (I (CL_Str "unsupported compiler-trust opaque spelling (") ++ CL_Name_render c ++
                  I (CL_Str ")"))))
      else
        CL_StateT_throw
          (CL_CheckError_notImplemented
             (I (CL_Str "unsupported compiler-trust opaque spelling (") ++ CL_Name_render c ++
                I (CL_Str ": pin ground constants absent)")))
    else
      CL_StateT_throw
        (CL_CheckError_notImplemented
           (I (CL_Str "unsupported compiler-trust opaque declaration (") ++ CL_Name_render c ++
              I (CL_Str ")")))
End

Definition CL_checkReducePin_FueledM_def:
  (CL_checkReducePin_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_Env -> CL_Name -> CL_Expr -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (env2:CL_Env)
    (c:CL_Name)
    (value:CL_Expr) =
    if CL_reduceStoredOk env2 c /\ CL_reduceElemOk env c then
      if CL_reducePinGuard env c then
        let valA = value in
        let pinA = CL_reduceDeclPin c in
        CL_FueledM_bind (ops.isDefEq env 0 valA pinA)
          (\(okPin:bool).
             if okPin then
               let x = CL_reduceCertVar c in
               CL_FueledM_bind (ops.isDefEq env 1 (CL_Expr_app valA x) x)
                 (\(ok:bool).
                    if ok then
                      CL_FueledM_pure ()
                    else
                      CL_FueledM_throw
                        (CL_CheckError_internal
                           (I (CL_Str "pinned compiler-trust opaque is not the identity (") ++
                              CL_Name_render c ++
                              I (CL_Str ")"))))
             else
               CL_FueledM_throw
                 (CL_CheckError_notImplemented
                    (I (CL_Str "unsupported compiler-trust opaque spelling (") ++ CL_Name_render c ++
                       I (CL_Str ")"))))
      else
        CL_FueledM_throw
          (CL_CheckError_notImplemented
             (I (CL_Str "unsupported compiler-trust opaque spelling (") ++ CL_Name_render c ++
                I (CL_Str ": pin ground constants absent)")))
    else
      CL_FueledM_throw
        (CL_CheckError_notImplemented
           (I (CL_Str "unsupported compiler-trust opaque declaration (") ++ CL_Name_render c ++
              I (CL_Str ")")))
End

(* Lean: ConLeche.checkQuotRecord  Kernel_Checker.lean:463 *)
Definition CL_checkQuotRecord_CheckM_def:
  (CL_checkQuotRecord_CheckM : CL_Env -> CL_QuotKind -> CL_ConstantVal -> (CL_CheckError, CL_Env) CL_Except)
    (env:CL_Env)
    (k:CL_QuotKind)
    (cv:CL_ConstantVal) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit). CL_installBasisDecl_CheckM env (CL_quotAt k cv)) in
             if CL_quotPredsOk (CL_Env_findQ env) k then
               xdo_jp ()
             else
               CL_Except_bind (CL_Except_error
                    (CL_CheckError_invalid (CL_Str "quotient declaration before what it needs"))) (\(xr1:unit).
               xdo_jp xr1)) in
    if CL_quotPinHit k cv then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error
           (case k of
              CL_QuotKind_sound => CL_CheckError_notImplemented (CL_Str "quotient soundness axiom mismatch")
            | _ => CL_CheckError_invalid (CL_Str "quotient declaration mismatch"))) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_checkQuotRecord_FueledM_def:
  (CL_checkQuotRecord_FueledM : CL_Env -> CL_QuotKind -> CL_ConstantVal -> num -> (CL_CheckError, CL_Env) CL_Except)
    (env:CL_Env)
    (k:CL_QuotKind)
    (cv:CL_ConstantVal) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit). CL_installBasisDecl_FueledM env (CL_quotAt k cv)) in
             if CL_quotPredsOk (CL_Env_findQ env) k then
               xdo_jp ()
             else
               CL_FueledM_bind
                 (CL_FueledM_throw
                    (CL_CheckError_invalid (CL_Str "quotient declaration before what it needs")))
                 (\(xr1:unit). xdo_jp xr1)) in
    if CL_quotPinHit k cv then
      xdo_jp ()
    else
      CL_FueledM_bind
        (CL_FueledM_throw
           (case k of
              CL_QuotKind_sound => CL_CheckError_notImplemented (CL_Str "quotient soundness axiom mismatch")
            | _ => CL_CheckError_invalid (CL_Str "quotient declaration mismatch")))
        (\(xr:unit). xdo_jp xr)
End
