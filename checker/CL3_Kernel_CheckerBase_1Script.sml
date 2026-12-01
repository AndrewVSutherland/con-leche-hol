Theory CL3_Kernel_CheckerBase_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_StateC CLT3_Kernel_Basis_Names
  CLT3_Kernel_CheckerBase CLT3_Kernel_CoreDefs CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_ExprOps
  CLT3_Kernel_Level CLT3_Kernel_Name CLT3_Kernel_TrustAxioms CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Level CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple
  CLT_Kernel_Name CL3_Kernel_TypeChecker_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.fueledOps  Kernel_CheckerBase.lean:36 *)
Definition CL_fueledOps_def:
  (CL_fueledOps : CL_CheckMode -> num -> CL_CheckerOps_CheckM) (mode:CL_CheckMode) (FF:num) =
    <| inferType := (\(env:CL_Env) (d:num) (e:CL_Expr). CL_inferTypeCore mode F env FF d e) ;
       isDefEq := (\(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr). CL_isDefEqCore mode F env FF d a b) ;
       ensureSort := (\(env:CL_Env) (d:num) (e:CL_Expr). CL_ensureSortCore mode F env FF d e) ;
       whnf := (\(env:CL_Env) (d:num) (e:CL_Expr). CL_whnf mode F env FF d e) |>
End

(* Lean: ConLeche.unresolvedConstsError  Kernel_CheckerBase.lean:46 *)
Definition CL_unresolvedConstsError_def:
  (CL_unresolvedConstsError : CL_String -> CL_Expr -> CL_CheckError) (where_:CL_String) (e:CL_Expr) =
    if CL_Expr_mentionsAnyConst [CL_sorryAxName] e then
      CL_CheckError_notImplemented (I (CL_Str "use of the sorryAx axiom in ") ++ I where_)
    else
      CL_CheckError_invalid (I (CL_Str "unknown constant in ") ++ I where_)
End

(* Lean: ConLeche.unresolvedConstsErrorL  Kernel_CheckerBase.lean:91 *)
Definition CL_unresolvedConstsErrorL_def:
  (CL_unresolvedConstsErrorL : bool -> CL_String -> CL_Expr -> CL_CheckError) (strOk:bool)
    (where_:CL_String)
    (e:CL_Expr) =
    if ~strOk /\ FST (CL_Expr_hasStrLitGo FEMPTY e) then
      CL_CheckError_notImplemented (CL_Str "string literals before the String support declarations")
    else
      CL_unresolvedConstsError where_ e
End

(* Lean: ConLeche.checkConstantVal  Kernel_CheckerBase.lean:101 *)
Definition CL_checkConstantVal_CheckM_def:
  (CL_checkConstantVal_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_ConstantVal -> bool -> bool -> bool -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (allowOp:bool)
    (allowReduce:bool)
    (allowSorry:bool) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               let xdo_jp = (\(xr3:unit).
                                        let xdo_jp = (\(xr4:unit).
                                                 let xdo_jp = (\(xr5:unit).
                                                          let xdo_jp = (\(xr6:unit).
                                                                   let xdo_jp = (\(xr7:unit).
                                                                            let xdo_jp = (\(xr8:unit).
                                                                                     let xdo_jp = (\(xr9:unit).
                                                                                              CL_Except_bind (ops.inferType
                                                                                                   env
                                                                                                   0
                                                                                                   cv.type) (\(stype:CL_Expr).
                                                                                              CL_Except_bind (ops.ensureSort
                                                                                                   env
                                                                                                   0
                                                                                                   stype) (\(xu:CL_Level).
                                                                                              CL_Except_ok
                                                                                                ()))) in
                                                                                     if CL_Expr_constsResolve
                                                                                          env
                                                                                          cv.type then
                                                                                       xdo_jp ()
                                                                                     else
                                                                                       CL_Except_bind (CL_Except_error
                                                                                            (CL_unresolvedConstsErrorL
                                                                                               (CL_strLitStored
                                                                                                  env)
                                                                                               (I
                                                                                                  (CL_Str
                                                                                                     "type of ") ++
                                                                                                  CL_Name_render
                                                                                                    cv.name)
                                                                                               cv.type)) (\(xr9:unit).
                                                                                       xdo_jp xr9)) in
                                                                            if CL_Expr_allLevelParamsDefined
                                                                                 cv.levelParams
                                                                                 cv.type then
                                                                              xdo_jp ()
                                                                            else
                                                                              CL_Except_bind (CL_Except_error
                                                                                   (CL_CheckError_invalid
                                                                                      (I
                                                                                         (CL_Str
                                                                                            "undeclared universe parameter in type of ") ++
                                                                                         CL_Name_render
                                                                                           cv.name))) (\(xr8:unit).
                                                                              xdo_jp xr8)) in
                                                                   if CL_Expr_hasFvar cv.type then
                                                                     CL_Except_bind (CL_Except_error
                                                                          (CL_CheckError_invalid
                                                                             (I
                                                                                (CL_Str
                                                                                   "unexpected free variable in type of ") ++
                                                                                CL_Name_render cv.name))) (\(xr7:unit).
                                                                     xdo_jp xr7)
                                                                   else
                                                                     xdo_jp ()) in
                                                          if CL_Expr_looseBVarsBounded 0 cv.type then
                                                            xdo_jp ()
                                                          else
                                                            CL_Except_bind (CL_Except_error
                                                                 (CL_CheckError_invalid
                                                                    (I
                                                                       (CL_Str
                                                                          "loose bound variable in type of ") ++
                                                                       CL_Name_render cv.name))) (\(xr6:unit).
                                                            xdo_jp xr6)) in
                                                 if CL_Name_nodup cv.levelParams then
                                                   xdo_jp ()
                                                 else
                                                   CL_Except_bind (CL_Except_error
                                                        (CL_CheckError_invalid
                                                           (I (CL_Str "duplicate universe parameters in ") ++
                                                              CL_Name_render cv.name))) (\(xr5:unit).
                                                   xdo_jp xr5)) in
                                        if CL_litShapeOk (CL_ConstantInfo_axiomInfo cv) then
                                          xdo_jp ()
                                        else
                                          CL_Except_bind (CL_Except_error
                                               (CL_CheckError_notImplemented
                                                  (I
                                                     (CL_Str
                                                        "a declaration at a literal's name with another shape (") ++
                                                     CL_Name_render cv.name ++
                                                     I (CL_Str ")")))) (\(xr4:unit).
                                          xdo_jp xr4)) in
                               if CL_sorryAxNameAt cv.name /\ ~allowSorry then
                                 CL_Except_bind (CL_Except_error
                                      (CL_CheckError_invalid
                                         (I (CL_Str "the tolerated axiom's name, not an axiom: ") ++
                                            CL_Name_render cv.name))) (\(xr3:unit).
                                 xdo_jp xr3)
                               else
                                 xdo_jp ()) in
                      if MEM cv.name CL_reduceOpNames /\ ~allowReduce then
                        CL_Except_bind (CL_Except_error
                             (CL_CheckError_invalid
                                (I (CL_Str "a compiler-trust name, not an opaque constant: ") ++
                                   CL_Name_render cv.name))) (\(xr2:unit).
                        xdo_jp xr2)
                      else
                        xdo_jp ()) in
             if CL_natOpName cv.name /\ ~allowOp then
               CL_Except_bind (CL_Except_error
                    (CL_CheckError_invalid
                       (I (CL_Str "a certified Nat operation's name, not a definition: ") ++
                          CL_Name_render cv.name))) (\(xr1:unit).
               xdo_jp xr1)
             else
               xdo_jp ()) in
    if IS_SOME (CL_Env_findQ env cv.name) then
      CL_Except_bind (CL_Except_error
           (CL_CheckError_invalid (I (CL_Str "duplicate declaration ") ++ CL_Name_render cv.name))) (\(xr:unit).
      xdo_jp xr)
    else
      xdo_jp ()
End

Definition CL_checkConstantVal_CheckCM_def:
  (CL_checkConstantVal_CheckCM : CL_CheckerOps -> CL_Env -> CL_ConstantVal -> bool -> bool -> bool -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (allowOp:bool)
    (allowReduce:bool)
    (allowSorry:bool) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               let xdo_jp = (\(xr3:unit).
                                        let xdo_jp = (\(xr4:unit).
                                                 let xdo_jp = (\(xr5:unit).
                                                          let xdo_jp = (\(xr6:unit).
                                                                   let xdo_jp = (\(xr7:unit).
                                                                            let xdo_jp = (\(xr8:unit).
                                                                                     let xdo_jp = (\(xr9:unit).
                                                                                              CL_StateT_bind (ops.inferType
                                                                                                   env
                                                                                                   0
                                                                                                   cv.type) (\(stype:CL_Expr).
                                                                                              CL_StateT_bind (ops.ensureSort
                                                                                                   env
                                                                                                   0
                                                                                                   stype) (\(xu:CL_Level).
                                                                                              CL_StateT_pure
                                                                                                ()))) in
                                                                                     if CL_Expr_constsResolve
                                                                                          env
                                                                                          cv.type then
                                                                                       xdo_jp ()
                                                                                     else
                                                                                       CL_StateT_bind (CL_StateT_throw
                                                                                            (CL_unresolvedConstsErrorL
                                                                                               (CL_strLitStored
                                                                                                  env)
                                                                                               (I
                                                                                                  (CL_Str
                                                                                                     "type of ") ++
                                                                                                  CL_Name_render
                                                                                                    cv.name)
                                                                                               cv.type)) (\(xr9:unit).
                                                                                       xdo_jp xr9)) in
                                                                            if CL_Expr_allLevelParamsDefined
                                                                                 cv.levelParams
                                                                                 cv.type then
                                                                              xdo_jp ()
                                                                            else
                                                                              CL_StateT_bind (CL_StateT_throw
                                                                                   (CL_CheckError_invalid
                                                                                      (I
                                                                                         (CL_Str
                                                                                            "undeclared universe parameter in type of ") ++
                                                                                         CL_Name_render
                                                                                           cv.name))) (\(xr8:unit).
                                                                              xdo_jp xr8)) in
                                                                   if CL_Expr_hasFvar cv.type then
                                                                     CL_StateT_bind (CL_StateT_throw
                                                                          (CL_CheckError_invalid
                                                                             (I
                                                                                (CL_Str
                                                                                   "unexpected free variable in type of ") ++
                                                                                CL_Name_render cv.name))) (\(xr7:unit).
                                                                     xdo_jp xr7)
                                                                   else
                                                                     xdo_jp ()) in
                                                          if CL_Expr_looseBVarsBounded 0 cv.type then
                                                            xdo_jp ()
                                                          else
                                                            CL_StateT_bind (CL_StateT_throw
                                                                 (CL_CheckError_invalid
                                                                    (I
                                                                       (CL_Str
                                                                          "loose bound variable in type of ") ++
                                                                       CL_Name_render cv.name))) (\(xr6:unit).
                                                            xdo_jp xr6)) in
                                                 if CL_Name_nodup cv.levelParams then
                                                   xdo_jp ()
                                                 else
                                                   CL_StateT_bind (CL_StateT_throw
                                                        (CL_CheckError_invalid
                                                           (I (CL_Str "duplicate universe parameters in ") ++
                                                              CL_Name_render cv.name))) (\(xr5:unit).
                                                   xdo_jp xr5)) in
                                        if CL_litShapeOk (CL_ConstantInfo_axiomInfo cv) then
                                          xdo_jp ()
                                        else
                                          CL_StateT_bind (CL_StateT_throw
                                               (CL_CheckError_notImplemented
                                                  (I
                                                     (CL_Str
                                                        "a declaration at a literal's name with another shape (") ++
                                                     CL_Name_render cv.name ++
                                                     I (CL_Str ")")))) (\(xr4:unit).
                                          xdo_jp xr4)) in
                               if CL_sorryAxNameAt cv.name /\ ~allowSorry then
                                 CL_StateT_bind (CL_StateT_throw
                                      (CL_CheckError_invalid
                                         (I (CL_Str "the tolerated axiom's name, not an axiom: ") ++
                                            CL_Name_render cv.name))) (\(xr3:unit).
                                 xdo_jp xr3)
                               else
                                 xdo_jp ()) in
                      if MEM cv.name CL_reduceOpNames /\ ~allowReduce then
                        CL_StateT_bind (CL_StateT_throw
                             (CL_CheckError_invalid
                                (I (CL_Str "a compiler-trust name, not an opaque constant: ") ++
                                   CL_Name_render cv.name))) (\(xr2:unit).
                        xdo_jp xr2)
                      else
                        xdo_jp ()) in
             if CL_natOpName cv.name /\ ~allowOp then
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid
                       (I (CL_Str "a certified Nat operation's name, not a definition: ") ++
                          CL_Name_render cv.name))) (\(xr1:unit).
               xdo_jp xr1)
             else
               xdo_jp ()) in
    if IS_SOME (CL_Env_findQ env cv.name) then
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid (I (CL_Str "duplicate declaration ") ++ CL_Name_render cv.name))) (\(xr:unit).
      xdo_jp xr)
    else
      xdo_jp ()
End

Definition CL_checkConstantVal_FueledM_def:
  (CL_checkConstantVal_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_ConstantVal -> bool -> bool -> bool -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (cv:CL_ConstantVal)
    (allowOp:bool)
    (allowReduce:bool)
    (allowSorry:bool) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               let xdo_jp = (\(xr3:unit).
                                        let xdo_jp = (\(xr4:unit).
                                                 let xdo_jp = (\(xr5:unit).
                                                          let xdo_jp = (\(xr6:unit).
                                                                   let xdo_jp = (\(xr7:unit).
                                                                            let xdo_jp = (\(xr8:unit).
                                                                                     let xdo_jp = (\(xr9:unit).
                                                                                              CL_FueledM_bind
                                                                                                (ops.inferType
                                                                                                   env
                                                                                                   0
                                                                                                   cv.type)
                                                                                                (\(stype:CL_Expr).
                                                                                                   CL_FueledM_bind
                                                                                                     (ops.ensureSort
                                                                                                        env
                                                                                                        0
                                                                                                        stype)
                                                                                                     (\(xu:CL_Level).
                                                                                                        CL_FueledM_pure
                                                                                                          ()))) in
                                                                                     if CL_Expr_constsResolve
                                                                                          env
                                                                                          cv.type then
                                                                                       xdo_jp ()
                                                                                     else
                                                                                       CL_FueledM_bind
                                                                                         (CL_FueledM_throw
                                                                                            (CL_unresolvedConstsErrorL
                                                                                               (CL_strLitStored
                                                                                                  env)
                                                                                               (I
                                                                                                  (CL_Str
                                                                                                     "type of ") ++
                                                                                                  CL_Name_render
                                                                                                    cv.name)
                                                                                               cv.type))
                                                                                         (\(xr9:unit).
                                                                                            xdo_jp xr9)) in
                                                                            if CL_Expr_allLevelParamsDefined
                                                                                 cv.levelParams
                                                                                 cv.type then
                                                                              xdo_jp ()
                                                                            else
                                                                              CL_FueledM_bind
                                                                                (CL_FueledM_throw
                                                                                   (CL_CheckError_invalid
                                                                                      (I
                                                                                         (CL_Str
                                                                                            "undeclared universe parameter in type of ") ++
                                                                                         CL_Name_render
                                                                                           cv.name)))
                                                                                (\(xr8:unit). xdo_jp xr8)) in
                                                                   if CL_Expr_hasFvar cv.type then
                                                                     CL_FueledM_bind
                                                                       (CL_FueledM_throw
                                                                          (CL_CheckError_invalid
                                                                             (I
                                                                                (CL_Str
                                                                                   "unexpected free variable in type of ") ++
                                                                                CL_Name_render cv.name)))
                                                                       (\(xr7:unit). xdo_jp xr7)
                                                                   else
                                                                     xdo_jp ()) in
                                                          if CL_Expr_looseBVarsBounded 0 cv.type then
                                                            xdo_jp ()
                                                          else
                                                            CL_FueledM_bind
                                                              (CL_FueledM_throw
                                                                 (CL_CheckError_invalid
                                                                    (I
                                                                       (CL_Str
                                                                          "loose bound variable in type of ") ++
                                                                       CL_Name_render cv.name)))
                                                              (\(xr6:unit). xdo_jp xr6)) in
                                                 if CL_Name_nodup cv.levelParams then
                                                   xdo_jp ()
                                                 else
                                                   CL_FueledM_bind
                                                     (CL_FueledM_throw
                                                        (CL_CheckError_invalid
                                                           (I (CL_Str "duplicate universe parameters in ") ++
                                                              CL_Name_render cv.name)))
                                                     (\(xr5:unit). xdo_jp xr5)) in
                                        if CL_litShapeOk (CL_ConstantInfo_axiomInfo cv) then
                                          xdo_jp ()
                                        else
                                          CL_FueledM_bind
                                            (CL_FueledM_throw
                                               (CL_CheckError_notImplemented
                                                  (I
                                                     (CL_Str
                                                        "a declaration at a literal's name with another shape (") ++
                                                     CL_Name_render cv.name ++
                                                     I (CL_Str ")"))))
                                            (\(xr4:unit). xdo_jp xr4)) in
                               if CL_sorryAxNameAt cv.name /\ ~allowSorry then
                                 CL_FueledM_bind
                                   (CL_FueledM_throw
                                      (CL_CheckError_invalid
                                         (I (CL_Str "the tolerated axiom's name, not an axiom: ") ++
                                            CL_Name_render cv.name)))
                                   (\(xr3:unit). xdo_jp xr3)
                               else
                                 xdo_jp ()) in
                      if MEM cv.name CL_reduceOpNames /\ ~allowReduce then
                        CL_FueledM_bind
                          (CL_FueledM_throw
                             (CL_CheckError_invalid
                                (I (CL_Str "a compiler-trust name, not an opaque constant: ") ++
                                   CL_Name_render cv.name)))
                          (\(xr2:unit). xdo_jp xr2)
                      else
                        xdo_jp ()) in
             if CL_natOpName cv.name /\ ~allowOp then
               CL_FueledM_bind
                 (CL_FueledM_throw
                    (CL_CheckError_invalid
                       (I (CL_Str "a certified Nat operation's name, not a definition: ") ++
                          CL_Name_render cv.name)))
                 (\(xr1:unit). xdo_jp xr1)
             else
               xdo_jp ()) in
    if IS_SOME (CL_Env_findQ env cv.name) then
      CL_FueledM_bind
        (CL_FueledM_throw
           (CL_CheckError_invalid (I (CL_Str "duplicate declaration ") ++ CL_Name_render cv.name)))
        (\(xr:unit). xdo_jp xr)
    else
      xdo_jp ()
End
