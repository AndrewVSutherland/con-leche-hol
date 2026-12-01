Theory CL3_Kernel_DeclCheck_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_StateC CLT3_Kernel_Basis_Names
  CLT3_Kernel_Checker CLT3_Kernel_CheckerBase CLT3_Kernel_CoreDefs CLT3_Kernel_DeclCheck CLT3_Kernel_Error
  CLT3_Kernel_FEnv CLT3_Kernel_Level CLT3_Kernel_Name CLT3_Kernel_NatOpPinSet CLT3_Kernel_TrustAxioms
  CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level
  CLT_Kernel_Name CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL3_Kernel_CheckerBase_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.constsResolveF  Kernel_DeclCheck.lean:30 *)
Definition CL_Expr_constsResolveF_def:
  ((CL_Expr_constsResolveF : CL_FEnv -> CL_Expr -> bool) (fe:CL_FEnv) (CL_Expr_bvar _) <=> T) /\
  ((CL_Expr_constsResolveF : CL_FEnv -> CL_Expr -> bool) (fe:CL_FEnv) (CL_Expr_sort _) <=> T) /\
  ((CL_Expr_constsResolveF : CL_FEnv -> CL_Expr -> bool) (fe:CL_FEnv) (CL_Expr_lit (CL_Literal_natVal _)) <=>
     (IS_SOME (CL_FEnv_findQ fe CL_natName) /\ IS_SOME (CL_FEnv_findQ fe CL_natZeroName)) /\
     IS_SOME (CL_FEnv_findQ fe CL_natSuccName)) /\
  ((CL_Expr_constsResolveF : CL_FEnv -> CL_Expr -> bool) (fe:CL_FEnv) (CL_Expr_lit (CL_Literal_strVal _)) <=>
     ((((((((IS_SOME (CL_FEnv_findQ fe CL_natName) /\ IS_SOME (CL_FEnv_findQ fe CL_natZeroName)) /\
            IS_SOME (CL_FEnv_findQ fe CL_natSuccName)) /\
           IS_SOME (CL_FEnv_findQ fe CL_stringName)) /\
          IS_SOME (CL_FEnv_findQ fe CL_stringOfListName)) /\
         IS_SOME (CL_FEnv_findQ fe CL_listName)) /\
        IS_SOME (CL_FEnv_findQ fe CL_listNilName)) /\
       IS_SOME (CL_FEnv_findQ fe CL_listConsName)) /\
      IS_SOME (CL_FEnv_findQ fe CL_charName)) /\
     IS_SOME (CL_FEnv_findQ fe CL_charOfNatName)) /\
  ((CL_Expr_constsResolveF : CL_FEnv -> CL_Expr -> bool) (fe:CL_FEnv) (CL_Expr_const n _) <=>
     IS_SOME (CL_FEnv_findQ fe n)) /\
  ((CL_Expr_constsResolveF : CL_FEnv -> CL_Expr -> bool) (fe:CL_FEnv) (CL_Expr_fvar _ ty) <=>
     CL_Expr_constsResolveF fe ty) /\
  ((CL_Expr_constsResolveF : CL_FEnv -> CL_Expr -> bool) (fe:CL_FEnv) (CL_Expr_app f a) <=>
     CL_Expr_constsResolveF fe f /\ CL_Expr_constsResolveF fe a) /\
  ((CL_Expr_constsResolveF : CL_FEnv -> CL_Expr -> bool) (fe:CL_FEnv) (CL_Expr_lam ty body) <=>
     CL_Expr_constsResolveF fe ty /\ CL_Expr_constsResolveF fe body) /\
  ((CL_Expr_constsResolveF : CL_FEnv -> CL_Expr -> bool) (fe:CL_FEnv) (CL_Expr_forallE ty body) <=>
     CL_Expr_constsResolveF fe ty /\ CL_Expr_constsResolveF fe body) /\
  ((CL_Expr_constsResolveF : CL_FEnv -> CL_Expr -> bool) (fe:CL_FEnv) (CL_Expr_letE ty vall body) <=>
     (CL_Expr_constsResolveF fe ty /\ CL_Expr_constsResolveF fe vall) /\ CL_Expr_constsResolveF fe body) /\
  ((CL_Expr_constsResolveF : CL_FEnv -> CL_Expr -> bool) (fe:CL_FEnv) (CL_Expr_proj s _ e) <=>
     IS_SOME (CL_FEnv_findQ fe s) /\ CL_Expr_constsResolveF fe e)
End

(* Lean: ConLeche.reducePinGuardF  Kernel_DeclCheck.lean:154 *)
Definition CL_reducePinGuardF_def:
  (CL_reducePinGuardF : CL_FEnv -> CL_Name -> bool) (fe:CL_FEnv) (c:CL_Name) <=>
    ((CL_Expr_looseBVarsBounded 0 (CL_reduceDeclPin c) /\ ~CL_Expr_hasFvar (CL_reduceDeclPin c)) /\
     CL_Expr_allLevelParamsDefined [] (CL_reduceDeclPin c)) /\
    CL_Expr_constsResolveF fe (CL_reduceDeclPin c)
End

(* Lean: ConLeche.divModCertGuardF  Kernel_DeclCheck.lean:171 *)
Definition CL_divModCertGuardF_def:
  (CL_divModCertGuardF : CL_FEnv -> CL_Name -> CL_Expr -> CL_Expr list -> CL_Expr -> CL_Expr -> bool)
    (fe:CL_FEnv)
    (c:CL_Name)
    (annVal:CL_Expr)
    (hyps:CL_Expr list)
    (eqE:CL_Expr)
    (proof:CL_Expr) <=>
    ((((CL_Expr_looseBVarsBounded 0 (CL_Expr_substConstAll c annVal proof) /\
        ~CL_Expr_hasFvar (CL_Expr_substConstAll c annVal proof)) /\
       CL_Expr_allLevelParamsDefined [] (CL_Expr_substConstAll c annVal proof)) /\
      CL_Expr_constsResolveF fe (CL_Expr_substConstAll c annVal proof)) /\
     EVERY (\(h:CL_Expr). CL_Expr_constsResolveF fe h) (MAP (CL_Expr_substConst0 c annVal) hyps)) /\
    CL_Expr_constsResolveF fe (CL_Expr_substConst0 c annVal eqE)
End

(* Lean: ConLeche.divModPinGuardF  Kernel_DeclCheck.lean:188 *)
Definition CL_divModPinGuardF_def:
  (CL_divModPinGuardF : CL_NatOpPinSet -> CL_FEnv -> CL_Name -> bool) (ps:CL_NatOpPinSet) (fe:CL_FEnv)
    (c:CL_Name) <=>
    (((CL_Expr_looseBVarsBounded 0 (CL_divModDeclPin ps c) /\ ~CL_Expr_hasFvar (CL_divModDeclPin ps c)) /\
      CL_Expr_allLevelParamsDefined [] (CL_divModDeclPin ps c)) /\
     CL_Expr_constsResolveF fe (CL_divModDeclPin ps c)) /\
    EVERY
      (\(p:CL_Name # CL_Expr).
         (((IS_SOME (CL_FEnv_findQ fe (FST p)) /\ ~CL_Expr_hasFvar (CL_typePinStoredF fe (FST p))) /\
           CL_Expr_looseBVarsBounded 0 (SND p)) /\
          ~CL_Expr_hasFvar (SND p)) /\
         CL_Expr_constsResolveF fe (SND p))
      (CL_divModTypePins ps c)
End

(* Lean: ConLeche.divModCertsGuardF  Kernel_DeclCheck.lean:197 *)
Definition CL_divModCertsGuardF_def:
  (CL_divModCertsGuardF : CL_NatOpPinSet -> CL_FEnv -> CL_Name -> CL_Expr -> bool) (ps:CL_NatOpPinSet)
    (fe:CL_FEnv)
    (c:CL_Name)
    (annVal:CL_Expr) <=>
    EVERY
      (\(p:(CL_Expr list # CL_Expr) # CL_Expr).
         CL_divModCertGuardF fe c annVal (FST (FST p)) (SND (FST p)) (SND p))
      (ZIP (CL_divModCertStmts c, CL_divModCertProofs ps c))
End

(* Lean: ConLeche.checkConstantValF  Kernel_DeclCheck.lean:218 *)
Definition CL_checkConstantValF_CheckM_def:
  (CL_checkConstantValF_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_ConstantVal -> bool -> bool -> bool -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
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
                                                                                                   fe.env
                                                                                                   0
                                                                                                   cv.type) (\(stype:CL_Expr).
                                                                                              CL_Except_bind (ops.ensureSort
                                                                                                   fe.env
                                                                                                   0
                                                                                                   stype) (\(xu:CL_Level).
                                                                                              CL_Except_ok
                                                                                                ()))) in
                                                                                     if CL_Expr_constsResolveF
                                                                                          fe
                                                                                          cv.type then
                                                                                       xdo_jp ()
                                                                                     else
                                                                                       CL_Except_bind (CL_Except_error
                                                                                            (CL_unresolvedConstsErrorL
                                                                                               fe.strLit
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
    if IS_SOME (CL_FEnv_findQ fe cv.name) then
      CL_Except_bind (CL_Except_error
           (CL_CheckError_invalid (I (CL_Str "duplicate declaration ") ++ CL_Name_render cv.name))) (\(xr:unit).
      xdo_jp xr)
    else
      xdo_jp ()
End

Definition CL_checkConstantValF_CheckCM_def:
  (CL_checkConstantValF_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_ConstantVal -> bool -> bool -> bool -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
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
                                                                                                   fe.env
                                                                                                   0
                                                                                                   cv.type) (\(stype:CL_Expr).
                                                                                              CL_StateT_bind (ops.ensureSort
                                                                                                   fe.env
                                                                                                   0
                                                                                                   stype) (\(xu:CL_Level).
                                                                                              CL_StateT_pure
                                                                                                ()))) in
                                                                                     if CL_Expr_constsResolveF
                                                                                          fe
                                                                                          cv.type then
                                                                                       xdo_jp ()
                                                                                     else
                                                                                       CL_StateT_bind (CL_StateT_throw
                                                                                            (CL_unresolvedConstsErrorL
                                                                                               fe.strLit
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
    if IS_SOME (CL_FEnv_findQ fe cv.name) then
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid (I (CL_Str "duplicate declaration ") ++ CL_Name_render cv.name))) (\(xr:unit).
      xdo_jp xr)
    else
      xdo_jp ()
End

Definition CL_checkConstantValF_FueledM_def:
  (CL_checkConstantValF_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_ConstantVal -> bool -> bool -> bool -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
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
                                                                                                   fe.env
                                                                                                   0
                                                                                                   cv.type)
                                                                                                (\(stype:CL_Expr).
                                                                                                   CL_FueledM_bind
                                                                                                     (ops.ensureSort
                                                                                                        fe.env
                                                                                                        0
                                                                                                        stype)
                                                                                                     (\(xu:CL_Level).
                                                                                                        CL_FueledM_pure
                                                                                                          ()))) in
                                                                                     if CL_Expr_constsResolveF
                                                                                          fe
                                                                                          cv.type then
                                                                                       xdo_jp ()
                                                                                     else
                                                                                       CL_FueledM_bind
                                                                                         (CL_FueledM_throw
                                                                                            (CL_unresolvedConstsErrorL
                                                                                               fe.strLit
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
    if IS_SOME (CL_FEnv_findQ fe cv.name) then
      CL_FueledM_bind
        (CL_FueledM_throw
           (CL_CheckError_invalid (I (CL_Str "duplicate declaration ") ++ CL_Name_render cv.name)))
        (\(xr:unit). xdo_jp xr)
    else
      xdo_jp ()
End

(* Lean: ConLeche.checkDivModCertsF  Kernel_DeclCheck.lean:251 *)
Definition CL_checkDivModCertsF_CheckM_def:
  (CL_checkDivModCertsF_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_Name -> CL_Expr -> (CL_Expr list # CL_Expr) list -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (c:CL_Name)
    (annVal:CL_Expr)
    []
    [] =
    CL_Except_ok T /\
  (CL_checkDivModCertsF_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_Name -> CL_Expr -> (CL_Expr list # CL_Expr) list -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (c:CL_Name)
    (annVal:CL_Expr)
    (((hyps:CL_Expr list), (eqE:CL_Expr)) :: (srest:(CL_Expr list # CL_Expr) list))
    ((proof:CL_Expr) :: (prest:CL_Expr list)) =
    (if CL_divModCertGuardF fe c annVal hyps eqE proof then
       let appliedA = CL_divModCertApplied (CL_Expr_substConstAll c annVal proof)
               (MAP (CL_Expr_substConst0 c annVal) hyps) in
       CL_Except_bind (ops.inferType fe.env 4 appliedA) (\(tp:CL_Expr).
       CL_Except_bind (ops.isDefEq fe.env 4 tp (CL_Expr_substConst0 c annVal eqE)) (\(r:bool).
       if r then CL_checkDivModCertsF_CheckM ops fe c annVal srest prest else CL_Except_ok F))
     else
       CL_Except_ok F) /\
  (CL_checkDivModCertsF_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_Name -> CL_Expr -> (CL_Expr list # CL_Expr) list -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (c:CL_Name)
    (annVal:CL_Expr)
    _
    _ =
    CL_Except_ok F
End

Definition CL_checkDivModCertsF_CheckCM_def:
  (CL_checkDivModCertsF_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_Name -> CL_Expr -> (CL_Expr list # CL_Expr) list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (c:CL_Name)
    (annVal:CL_Expr)
    []
    [] =
    CL_StateT_pure T /\
  (CL_checkDivModCertsF_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_Name -> CL_Expr -> (CL_Expr list # CL_Expr) list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (c:CL_Name)
    (annVal:CL_Expr)
    (((hyps:CL_Expr list), (eqE:CL_Expr)) :: (srest:(CL_Expr list # CL_Expr) list))
    ((proof:CL_Expr) :: (prest:CL_Expr list)) =
    (if CL_divModCertGuardF fe c annVal hyps eqE proof then
       let appliedA = CL_divModCertApplied (CL_Expr_substConstAll c annVal proof)
               (MAP (CL_Expr_substConst0 c annVal) hyps) in
       CL_StateT_bind (ops.inferType fe.env 4 appliedA) (\(tp:CL_Expr).
       CL_StateT_bind (ops.isDefEq fe.env 4 tp (CL_Expr_substConst0 c annVal eqE)) (\(r:bool).
       if r then CL_checkDivModCertsF_CheckCM ops fe c annVal srest prest else CL_StateT_pure F))
     else
       CL_StateT_pure F) /\
  (CL_checkDivModCertsF_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_Name -> CL_Expr -> (CL_Expr list # CL_Expr) list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (c:CL_Name)
    (annVal:CL_Expr)
    _
    _ =
    CL_StateT_pure F
End

Definition CL_checkDivModCertsF_FueledM_def:
  (CL_checkDivModCertsF_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_Name -> CL_Expr -> (CL_Expr list # CL_Expr) list -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (c:CL_Name)
    (annVal:CL_Expr)
    []
    [] =
    CL_FueledM_pure T /\
  (CL_checkDivModCertsF_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_Name -> CL_Expr -> (CL_Expr list # CL_Expr) list -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (c:CL_Name)
    (annVal:CL_Expr)
    (((hyps:CL_Expr list), (eqE:CL_Expr)) :: (srest:(CL_Expr list # CL_Expr) list))
    ((proof:CL_Expr) :: (prest:CL_Expr list)) =
    (if CL_divModCertGuardF fe c annVal hyps eqE proof then
       let appliedA = CL_divModCertApplied (CL_Expr_substConstAll c annVal proof)
               (MAP (CL_Expr_substConst0 c annVal) hyps) in
       CL_FueledM_bind (ops.inferType fe.env 4 appliedA)
         (\(tp:CL_Expr).
            CL_FueledM_bind (ops.isDefEq fe.env 4 tp (CL_Expr_substConst0 c annVal eqE))
              (\(r:bool).
                 if r then CL_checkDivModCertsF_FueledM ops fe c annVal srest prest else CL_FueledM_pure F))
     else
       CL_FueledM_pure F) /\
  (CL_checkDivModCertsF_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_Name -> CL_Expr -> (CL_Expr list # CL_Expr) list -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (c:CL_Name)
    (annVal:CL_Expr)
    _
    _ =
    CL_FueledM_pure F
End

(* Lean: ConLeche.checkTypePinsF  Kernel_DeclCheck.lean:267 *)
Definition CL_checkTypePinsF_CheckM_def:
  (CL_checkTypePinsF_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> (CL_Name # CL_Expr) list -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    [] =
    CL_Except_ok T /\
  (CL_checkTypePinsF_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> (CL_Name # CL_Expr) list -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    ((p:CL_Name # CL_Expr) :: (rest:(CL_Name # CL_Expr) list)) =
    CL_Except_bind (ops.isDefEq fe.env 0 (CL_typePinStoredF fe (FST p)) (SND p)) (\(r:bool).
    if r then CL_checkTypePinsF_CheckM ops fe rest else CL_Except_ok F)
End

Definition CL_checkTypePinsF_CheckCM_def:
  (CL_checkTypePinsF_CheckCM : CL_CheckerOps -> CL_FEnv -> (CL_Name # CL_Expr) list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    [] =
    CL_StateT_pure T /\
  (CL_checkTypePinsF_CheckCM : CL_CheckerOps -> CL_FEnv -> (CL_Name # CL_Expr) list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    ((p:CL_Name # CL_Expr) :: (rest:(CL_Name # CL_Expr) list)) =
    CL_StateT_bind (ops.isDefEq fe.env 0 (CL_typePinStoredF fe (FST p)) (SND p)) (\(r:bool).
    if r then CL_checkTypePinsF_CheckCM ops fe rest else CL_StateT_pure F)
End

Definition CL_checkTypePinsF_FueledM_def:
  (CL_checkTypePinsF_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> (CL_Name # CL_Expr) list -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    [] =
    CL_FueledM_pure T /\
  (CL_checkTypePinsF_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> (CL_Name # CL_Expr) list -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    ((p:CL_Name # CL_Expr) :: (rest:(CL_Name # CL_Expr) list)) =
    CL_FueledM_bind (ops.isDefEq fe.env 0 (CL_typePinStoredF fe (FST p)) (SND p))
      (\(r:bool). if r then CL_checkTypePinsF_FueledM ops fe rest else CL_FueledM_pure F)
End

(* Lean: ConLeche.checkDivModPinAtF  Kernel_DeclCheck.lean:276 *)
Definition CL_checkDivModPinAtF_CheckM_def:
  (CL_checkDivModPinAtF_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_Name -> CL_Expr -> CL_NatOpPinSet -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (c:CL_Name)
    (value':CL_Expr)
    (ps:CL_NatOpPinSet) =
    CL_Except_bind (CL_checkTypePinsF_CheckM ops fe (CL_divModTypePins ps c)) (\(r:bool).
    if r then
      let pinA = CL_divModDeclPin ps c in
      CL_Except_bind (ops.isDefEq fe.env 0 value' pinA) (\(okPin:bool).
      if okPin then
        CL_checkDivModCertsF_CheckM ops fe c value' (CL_divModCertStmts c) (CL_divModCertProofs ps c)
      else
        CL_Except_ok F)
    else
      CL_Except_ok F)
End

Definition CL_checkDivModPinAtF_CheckCM_def:
  (CL_checkDivModPinAtF_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_Name -> CL_Expr -> CL_NatOpPinSet -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (c:CL_Name)
    (value':CL_Expr)
    (ps:CL_NatOpPinSet) =
    CL_StateT_bind (CL_checkTypePinsF_CheckCM ops fe (CL_divModTypePins ps c)) (\(r:bool).
    if r then
      let pinA = CL_divModDeclPin ps c in
      CL_StateT_bind (ops.isDefEq fe.env 0 value' pinA) (\(okPin:bool).
      if okPin then
        CL_checkDivModCertsF_CheckCM ops fe c value' (CL_divModCertStmts c) (CL_divModCertProofs ps c)
      else
        CL_StateT_pure F)
    else
      CL_StateT_pure F)
End

Definition CL_checkDivModPinAtF_FueledM_def:
  (CL_checkDivModPinAtF_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_Name -> CL_Expr -> CL_NatOpPinSet -> num -> (CL_CheckError, bool) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (c:CL_Name)
    (value':CL_Expr)
    (ps:CL_NatOpPinSet) =
    CL_FueledM_bind (CL_checkTypePinsF_FueledM ops fe (CL_divModTypePins ps c))
      (\(r:bool).
         if r then
           let pinA = CL_divModDeclPin ps c in
           CL_FueledM_bind (ops.isDefEq fe.env 0 value' pinA)
             (\(okPin:bool).
                if okPin then
                  CL_checkDivModCertsF_FueledM ops fe c value' (CL_divModCertStmts c)
                    (CL_divModCertProofs ps c)
                else
                  CL_FueledM_pure F)
         else
           CL_FueledM_pure F)
End

(* Lean: ConLeche.checkDivModPinLoopF  Kernel_DeclCheck.lean:288 *)
Definition CL_checkDivModPinLoopF_CheckCM_def:
  (CL_checkDivModPinLoopF_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_Name -> CL_Expr -> CL_NatOpPinSet list -> CL_String list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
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
  (CL_checkDivModPinLoopF_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_Name -> CL_Expr -> CL_NatOpPinSet list -> CL_String list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (c:CL_Name)
    (value':CL_Expr)
    ((ps:CL_NatOpPinSet) :: (rest:CL_NatOpPinSet list))
    (tried:CL_String list) =
    (if CL_divModPinGuardF ps fe c /\ CL_divModCertsGuardF ps fe c value' then
       CL_StateT_bind (CL_checkDivModPinAtF_CheckCM ops fe c value' ps) (\(r:bool).
       if r then
         CL_StateT_pure ()
       else
         CL_checkDivModPinLoopF_CheckCM ops fe c value' rest (tried ++ [CL_divModAttemptReason ps]))
     else
       CL_checkDivModPinLoopF_CheckCM ops fe c value' rest
         (tried ++ [I ps.toolchain ++ I (CL_Str ": pin or certificate ground constants absent")]))
End

(* Lean: ConLeche.checkDivModPinF  Kernel_DeclCheck.lean:305 *)
Definition CL_checkDivModPinF_CheckCM_def:
  (CL_checkDivModPinF_CheckCM : CL_CheckerOps -> CL_NatOpPinSet list -> CL_FEnv -> CL_FEnv -> CL_Name -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (pins:CL_NatOpPinSet list)
    (fe:CL_FEnv)
    (fe2:CL_FEnv)
    (c:CL_Name) =
    if CL_divModEnvGuardF fe2 c then
      case CL_FEnv_findQ fe2 c of
        SOME (CL_ConstantInfo_defnInfo _ value' _) => CL_checkDivModPinLoopF_CheckCM ops fe c value' pins []
      | _ =>
            CL_StateT_throw
              (CL_CheckError_internal
                 (I (CL_Str "Nat.div/mod operation not stored (") ++ CL_Name_render c ++ I (CL_Str ")")))
    else
      CL_StateT_throw
        (CL_CheckError_notImplemented
           (I (CL_Str "unsupported Nat.div/mod environment (") ++ CL_Name_render c ++ I (CL_Str ")")))
End

(* Lean: ConLeche.checkReducePinF  Kernel_DeclCheck.lean:317 *)
Definition CL_checkReducePinF_CheckCM_def:
  (CL_checkReducePinF_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_FEnv -> CL_Name -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (fe2:CL_FEnv)
    (c:CL_Name)
    (value:CL_Expr) =
    if CL_reduceStoredOkF fe2 c /\ CL_reduceElemOkF fe c then
      if CL_reducePinGuardF fe c then
        let valA = value in
        let pinA = CL_reduceDeclPin c in
        CL_StateT_bind (ops.isDefEq fe.env 0 valA pinA) (\(okPin:bool).
        if okPin then
          let x = CL_reduceCertVar c in
          CL_StateT_bind (ops.isDefEq fe.env 1 (CL_Expr_app valA x) x) (\(ok:bool).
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
