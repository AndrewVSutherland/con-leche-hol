Theory CLT3_Cached_ParsedC
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_CheckerC CLT3_Cached_CoreC CLT3_Cached_ExprOpsC CLT3_Cached_IndPass CLT3_Cached_IotaReadC CLT3_Cached_StateC CLT3_Kernel_Basis CLT3_Kernel_Basis_Names CLT3_Kernel_Checker CLT3_Kernel_Core CLT3_Kernel_CoreDefs CLT3_Kernel_DeclCheck CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Name CLT3_Kernel_NatOpPinSet CLT3_Kernel_StdAxioms CLT3_Kernel_TrustAxioms CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.checkDefnValCI  ConLeche/Cached/ParsedC.lean:37-54 *)
Definition CL_Cached_checkDefnValCI_def:
  CL_Cached_checkDefnValCI mode (fe:CL_FEnv) (cv:CL_ConstantVal) value (hint:CL_ReducibilityHint) =
    let xdo_jp = (\xr.
             let xdo_jp = (\xr1.
                      let jv = value in
                      let xdo_jp = (\xr2.
                               let xdo_jp = (\xr3.
                                        CL_StateT_bind (CL_Cached_inferI mode fe F CL_checkFuel F 0 jv) (\jvt.
                                        CL_StateT_bind (CL_Cached_defeqI mode fe F CL_checkFuel 0 jvt cv.type) (\r.
                                        let xdo_jp = (\xr4. CL_StateT_pure (CL_ConstantInfo_defnInfo cv jv hint)) in
                                        if r then
                                          xdo_jp ()
                                        else
                                          CL_StateT_bind (CL_StateT_throw
                                               (CL_CheckError_invalid
                                                  (I (CL_Str "type mismatch in definition ") ++
                                                     CL_Name_render cv.name))) (\xr4.
                                          xdo_jp xr4)))) in
                               if CL_Cached_constsResolveFC fe jv then
                                 xdo_jp ()
                               else
                                 CL_StateT_bind (CL_StateT_throw
                                      (CL_Cached_unresolvedConstsErrorLC fe.strLit
                                         (I (CL_Str "value of ") ++ CL_Name_render cv.name)
                                         jv)) (\xr3.
                                 xdo_jp xr3)) in
                      if CL_Expr_allLevelParamsDefinedC cv.levelParams jv then
                        xdo_jp ()
                      else
                        CL_StateT_bind (CL_StateT_throw
                             (CL_CheckError_invalid
                                (I (CL_Str "undeclared universe parameter in value of ") ++
                                   CL_Name_render cv.name))) (\xr2.
                        xdo_jp xr2)) in
             if CL_Expr_hasFvar value then
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid
                       (I (CL_Str "unexpected free variable in value of ") ++ CL_Name_render cv.name))) (\xr1.
               xdo_jp xr1)
             else
               xdo_jp ()) in
    if CL_Expr_looseBVarsBounded 0 value then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid (I (CL_Str "loose bound variable in value of ") ++ CL_Name_render cv.name))) (\xr.
      xdo_jp xr)
End

(* Lean: ConLeche.Cached.divModCertGuardC  ConLeche/Cached/ParsedC.lean:143-149 *)
Definition CL_Cached_divModCertGuardC_def:
  CL_Cached_divModCertGuardC (fe:CL_FEnv) c annVal hyps eqE sp <=>
    ((((CL_Expr_looseBVarsBounded 0 sp /\ ~CL_Expr_hasFvar sp) /\ CL_Expr_allLevelParamsDefinedC [] sp) /\
      CL_Cached_constsResolveFC fe sp) /\
     EVERY (\h. CL_Cached_constsResolveFC fe h) (MAP (CL_Expr_substConst0 c annVal) hyps)) /\
    CL_Cached_constsResolveFC fe (CL_Expr_substConst0 c annVal eqE)
End

(* Lean: ConLeche.Cached.checkDivModCertsC  ConLeche/Cached/ParsedC.lean:168-180 *)
Definition CL_Cached_checkDivModCertsC_def:
  CL_Cached_checkDivModCertsC mode (fe:CL_FEnv) c annVal [] [] = CL_StateT_pure T /\
  CL_Cached_checkDivModCertsC mode (fe:CL_FEnv) c annVal ((hyps, eqE) :: srest) (sp :: prest) =
    (if CL_Cached_divModCertGuardC fe c annVal hyps eqE sp then
       CL_StateT_bind (CL_Cached_inferI mode fe F CL_checkFuel F 4
            (CL_divModCertApplied sp (MAP (CL_Expr_substConst0 c annVal) hyps))) (\tp.
       CL_StateT_bind (CL_Cached_defeqI mode fe F CL_checkFuel 4 tp (CL_Expr_substConst0 c annVal eqE)) (\r.
       if r then CL_Cached_checkDivModCertsC mode fe c annVal srest prest else CL_StateT_pure F))
     else
       CL_StateT_pure F) /\
  CL_Cached_checkDivModCertsC mode (fe:CL_FEnv) c annVal _ _ = CL_StateT_pure F
End

(* Lean: ConLeche.Cached.checkTypePinsC  ConLeche/Cached/ParsedC.lean:160-166 *)
Definition CL_Cached_checkTypePinsC_def:
  CL_Cached_checkTypePinsC mode (fe:CL_FEnv) [] = CL_StateT_pure T /\
  CL_Cached_checkTypePinsC mode (fe:CL_FEnv) (p :: rest) =
    CL_StateT_bind (CL_Cached_defeqI mode fe F CL_checkFuel 0 (CL_typePinStoredF fe (FST p)) (SND p)) (\r.
    if r then CL_Cached_checkTypePinsC mode fe rest else CL_StateT_pure F)
End

(* Lean: ConLeche.Cached.checkDivModPinAtC  ConLeche/Cached/ParsedC.lean:182-189 *)
Definition CL_Cached_checkDivModPinAtC_def:
  CL_Cached_checkDivModPinAtC mode (fe:CL_FEnv) c value' ps sps =
    CL_StateT_bind (CL_Cached_checkTypePinsC mode fe (CL_divModTypePins ps c)) (\r.
    if r then
      CL_StateT_bind (CL_Cached_defeqI mode fe F CL_checkFuel 0 value' (CL_divModDeclPin ps c)) (\r1.
      if r1 then
        CL_Cached_checkDivModCertsC mode fe c value' (CL_divModCertStmts c) sps
      else
        CL_StateT_pure F)
    else
      CL_StateT_pure F)
End

(* Lean: ConLeche.Cached.divModPinGuardC  ConLeche/Cached/ParsedC.lean:151-158 *)
Definition CL_Cached_divModPinGuardC_def:
  CL_Cached_divModPinGuardC ps (fe:CL_FEnv) c <=>
    (((CL_Expr_looseBVarsBounded 0 (CL_divModDeclPin ps c) /\ ~CL_Expr_hasFvar (CL_divModDeclPin ps c)) /\
      CL_Expr_allLevelParamsDefinedC [] (CL_divModDeclPin ps c)) /\
     CL_Cached_constsResolveFC fe (CL_divModDeclPin ps c)) /\
    EVERY
      (\p.
         (((IS_SOME (CL_FEnv_findQ fe (FST p)) /\ ~CL_Expr_hasFvar (CL_typePinStoredF fe (FST p))) /\
           CL_Expr_looseBVarsBounded 0 (SND p)) /\
          ~CL_Expr_hasFvar (SND p)) /\
         CL_Cached_constsResolveFC fe (SND p))
      (CL_divModTypePins ps c)
End

(* Lean: ConLeche.Cached.checkDivModPinLoopC  ConLeche/Cached/ParsedC.lean:191-209 *)
Definition CL_Cached_checkDivModPinLoopC_def:
  CL_Cached_checkDivModPinLoopC mode (fe:CL_FEnv) c value' [] tried =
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
  CL_Cached_checkDivModPinLoopC mode (fe:CL_FEnv) c value' (ps :: rest) tried =
    (let sps = MAP (CL_Expr_substConstAllC c value') (CL_divModCertProofs ps c) in
     if CL_Cached_divModPinGuardC ps fe c /\
        EVERY (\p. CL_Cached_divModCertGuardC fe c value' (FST (FST p)) (SND (FST p)) (SND p))
          (ZIP (CL_divModCertStmts c, sps)) then
       CL_StateT_bind (CL_Cached_checkDivModPinAtC mode fe c value' ps sps) (\r.
       if r then
         CL_StateT_pure ()
       else
         CL_Cached_checkDivModPinLoopC mode fe c value' rest (tried ++ [CL_divModAttemptReason ps]))
     else
       CL_Cached_checkDivModPinLoopC mode fe c value' rest
         (tried ++ [I ps.toolchain ++ I (CL_Str ": pin or certificate ground constants absent")]))
End

(* Lean: ConLeche.Cached.checkDivModPinC  ConLeche/Cached/ParsedC.lean:211-219 *)
Definition CL_Cached_checkDivModPinC_def:
  CL_Cached_checkDivModPinC mode pins (fe:CL_FEnv) (fe2:CL_FEnv) c =
    if CL_divModEnvGuardF fe2 c then
      case CL_FEnv_findQ fe2 c of
        SOME (CL_ConstantInfo_defnInfo _ value' _) => CL_Cached_checkDivModPinLoopC mode fe c value' pins []
      | _ =>
            CL_StateT_throw
              (CL_CheckError_internal
                 (I (CL_Str "Nat.div/mod operation not stored (") ++ CL_Name_render c ++ I (CL_Str ")")))
    else
      CL_StateT_throw
        (CL_CheckError_notImplemented
           (I (CL_Str "unsupported Nat.div/mod environment (") ++ CL_Name_render c ++ I (CL_Str ")")))
End

(* Lean: ConLeche.Cached.checkIndDeclC  ConLeche/Cached/ParsedC.lean:106-126 *)
Definition CL_Cached_checkIndDeclC_def:
  CL_Cached_checkIndDeclC mode (fe:CL_FEnv) block nP =
    if CL_indParamsOk nP block then
      case CL_readBlock nP block of
        CL_Except_ok p =>
            CL_StateT_bind (CL_Cached_checkBlockKS mode fe block p) (\(fe':CL_FEnv).
            case CL_Cached_blockReadsOkC (CL_FEnv_findQ fe') p of
              CL_Except_ok _ => CL_StateT_pure fe'
            | CL_Except_error e => CL_StateT_throw e)
      | CL_Except_error e => CL_StateT_throw e
    else
      CL_StateT_throw (CL_CheckError_invalid (CL_Str "number of parameters mismatch"))
End

(* Lean: ConLeche.Cached.checkOpaqueValCI  ConLeche/Cached/ParsedC.lean:78-94 *)
Definition CL_Cached_checkOpaqueValCI_def:
  CL_Cached_checkOpaqueValCI mode (fe:CL_FEnv) (cv:CL_ConstantVal) value =
    let xdo_jp = (\xr.
             let xdo_jp = (\xr1.
                      let jv = value in
                      let xdo_jp = (\xr2.
                               let xdo_jp = (\xr3.
                                        CL_StateT_bind (CL_Cached_inferI mode fe F CL_checkFuel F 0 jv) (\jvt.
                                        CL_StateT_bind (CL_Cached_defeqI mode fe F CL_checkFuel 0 jvt cv.type) (\r.
                                        let xdo_jp = (\xr4. CL_StateT_pure (CL_ConstantInfo_axiomInfo cv)) in
                                        if r then
                                          xdo_jp ()
                                        else
                                          CL_StateT_bind (CL_StateT_throw
                                               (CL_CheckError_invalid
                                                  (I (CL_Str "type mismatch in opaque ") ++
                                                     CL_Name_render cv.name))) (\xr4.
                                          xdo_jp xr4)))) in
                               if CL_Cached_constsResolveFC fe jv then
                                 xdo_jp ()
                               else
                                 CL_StateT_bind (CL_StateT_throw
                                      (CL_Cached_unresolvedConstsErrorLC fe.strLit
                                         (I (CL_Str "value of ") ++ CL_Name_render cv.name)
                                         jv)) (\xr3.
                                 xdo_jp xr3)) in
                      if CL_Expr_allLevelParamsDefinedC cv.levelParams jv then
                        xdo_jp ()
                      else
                        CL_StateT_bind (CL_StateT_throw
                             (CL_CheckError_invalid
                                (I (CL_Str "undeclared universe parameter in value of ") ++
                                   CL_Name_render cv.name))) (\xr2.
                        xdo_jp xr2)) in
             if CL_Expr_hasFvar value then
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid
                       (I (CL_Str "unexpected free variable in value of ") ++ CL_Name_render cv.name))) (\xr1.
               xdo_jp xr1)
             else
               xdo_jp ()) in
    if CL_Expr_looseBVarsBounded 0 value then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid (I (CL_Str "loose bound variable in value of ") ++ CL_Name_render cv.name))) (\xr.
      xdo_jp xr)
End

(* Lean: ConLeche.Cached.checkQuotRecordC  ConLeche/Cached/ParsedC.lean:96-104 *)
Definition CL_Cached_checkQuotRecordC_def:
  (CL_Cached_checkQuotRecordC : CL_FEnv -> CL_QuotKind -> CL_ConstantVal -> CL_Cached_CState -> (CL_CheckError, CL_FEnv # CL_Cached_CState) CL_Except)
    (fe:CL_FEnv)
    k
    (cv:CL_ConstantVal) =
    let xdo_jp = (\xr.
             let xdo_jp = (\xr1. CL_installBasisDeclF fe (CL_quotAt k cv)) in
             if CL_quotPredsOk (CL_FEnv_findQ fe) k then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid (CL_Str "quotient declaration before what it needs"))) (\xr1.
               xdo_jp xr1)) in
    if CL_quotPinHit k cv then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (case k of
              CL_QuotKind_sound => CL_CheckError_notImplemented (CL_Str "quotient soundness axiom mismatch")
            | _ => CL_CheckError_invalid (CL_Str "quotient declaration mismatch"))) (\xr.
      xdo_jp xr)
End

(* Lean: ConLeche.Cached.reducePinGuardC  ConLeche/Cached/ParsedC.lean:221-225 *)
Definition CL_Cached_reducePinGuardC_def:
  CL_Cached_reducePinGuardC (fe:CL_FEnv) c <=>
    ((CL_Expr_looseBVarsBounded 0 (CL_reduceDeclPin c) /\ ~CL_Expr_hasFvar (CL_reduceDeclPin c)) /\
     CL_Expr_allLevelParamsDefinedC [] (CL_reduceDeclPin c)) /\
    CL_Cached_constsResolveFC fe (CL_reduceDeclPin c)
End

(* Lean: ConLeche.Cached.checkReducePinC  ConLeche/Cached/ParsedC.lean:227-245 *)
Definition CL_Cached_checkReducePinC_def:
  CL_Cached_checkReducePinC mode (fe:CL_FEnv) (fe2:CL_FEnv) c value =
    if CL_reduceStoredOkF fe2 c /\ CL_reduceElemOkF fe c then
      if CL_Cached_reducePinGuardC fe c then
        let valA = value in
        let pinA = CL_reduceDeclPin c in
        CL_StateT_bind (CL_Cached_defeqI mode fe F CL_checkFuel 0 valA pinA) (\okPin.
        if okPin then
          let x = CL_reduceCertVar c in
          CL_StateT_bind (CL_Cached_defeqI mode fe F CL_checkFuel 1 (CL_Expr_app valA x) x) (\ok.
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

(* Lean: ConLeche.Cached.checkThmValCI  ConLeche/Cached/ParsedC.lean:56-76 *)
Definition CL_Cached_checkThmValCI_def:
  CL_Cached_checkThmValCI mode (fe:CL_FEnv) (cv:CL_ConstantVal) value =
    CL_StateT_bind (CL_Cached_inferI mode fe F CL_checkFuel F 0 cv.type) (\jsty.
    CL_StateT_bind (CL_Cached_opSIxC mode fe 0 jsty) (\u.
    CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") (CL_Level_isEquiv u CL_Level_zero)) (\r.
    let xdo_jp = (\xr.
             let xdo_jp = (\xr1.
                      let xdo_jp = (\xr2.
                               let jv = value in
                               let xdo_jp = (\xr3.
                                        let xdo_jp = (\xr4.
                                                 CL_StateT_bind (CL_Cached_inferI mode fe F CL_checkFuel F 0 jv) (\jvt.
                                                 CL_StateT_bind (CL_Cached_defeqI mode fe F CL_checkFuel 0 jvt cv.type) (\r1.
                                                 let xdo_jp = (\xr5. CL_StateT_pure (CL_ConstantInfo_thmInfo cv)) in
                                                 if r1 then
                                                   xdo_jp ()
                                                 else
                                                   CL_StateT_bind (CL_StateT_throw
                                                        (CL_CheckError_invalid
                                                           (I (CL_Str "type mismatch in theorem ") ++
                                                              CL_Name_render cv.name))) (\xr5.
                                                   xdo_jp xr5)))) in
                                        if CL_Cached_constsResolveFC fe jv then
                                          xdo_jp ()
                                        else
                                          CL_StateT_bind (CL_StateT_throw
                                               (CL_Cached_unresolvedConstsErrorLC fe.strLit
                                                  (I (CL_Str "value of ") ++ CL_Name_render cv.name)
                                                  jv)) (\xr4.
                                          xdo_jp xr4)) in
                               if CL_Expr_allLevelParamsDefinedC cv.levelParams jv then
                                 xdo_jp ()
                               else
                                 CL_StateT_bind (CL_StateT_throw
                                      (CL_CheckError_invalid
                                         (I (CL_Str "undeclared universe parameter in value of ") ++
                                            CL_Name_render cv.name))) (\xr3.
                                 xdo_jp xr3)) in
                      if CL_Expr_hasFvar value then
                        CL_StateT_bind (CL_StateT_throw
                             (CL_CheckError_invalid
                                (I (CL_Str "unexpected free variable in value of ") ++
                                   CL_Name_render cv.name))) (\xr2.
                        xdo_jp xr2)
                      else
                        xdo_jp ()) in
             if CL_Expr_looseBVarsBounded 0 value then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid
                       (I (CL_Str "loose bound variable in value of ") ++ CL_Name_render cv.name))) (\xr1.
               xdo_jp xr1)) in
    if r then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (I (CL_Str "type of theorem ") ++ CL_Name_render cv.name ++
                 I (CL_Str " is not a proposition")))) (\xr.
      xdo_jp xr))))
End

(* Lean: ConLeche.Cached.checkDeclKindC  ConLeche/Cached/ParsedC.lean:247-318 *)
Definition CL_Cached_checkDeclKindC_def:
  CL_Cached_checkDeclKindC mode pins (fe:CL_FEnv) (CL_Declaration_defnDecl cv value hint) =
    CL_StateT_bind (CL_Cached_checkConstantValC mode fe cv T F F) (\xr.
    CL_StateT_bind (CL_Cached_checkDefnValCI mode fe cv value hint) (\ci.
    let xdo_jp = (\xr1.
             let xdo_jp = (\xr2. CL_StateT_pure (CL_FEnv_push fe ci)) in
             if MEM cv.name CL_natDivModNames then
               CL_StateT_bind (CL_Cached_checkDivModPinC mode pins fe (CL_FEnv_overlay fe [ci]) cv.name) (\xr2.
               xdo_jp xr2)
             else
               xdo_jp ()) in
    if MEM cv.name CL_natOpNames then
      let fe2 = CL_FEnv_overlay fe [ci] in
      let xdo_jp1 = (\xr1.
               case CL_FEnv_findQ fe2 cv.name of
                 SOME (CL_ConstantInfo_defnInfo _ value' _) =>
                     CL_StateT_bind (CL_certifyNatEqs (CL_Cached_sharedOpsC mode fe) fe.env
                          (MAP
                             (\eq.
                                (CL_Expr_substConst0 cv.name value' (FST eq),
                                 CL_Expr_substConst0 cv.name value' (SND eq)))
                             (CL_natOpEquations 0 cv.name))) (\ok.
                     if ok then
                       xdo_jp ()
                     else
                       CL_StateT_bind (CL_StateT_throw
                            (CL_CheckError_notImplemented
                               (I (CL_Str "nonstandard structural Nat operation (") ++
                                  CL_Name_render cv.name ++
                                  I (CL_Str ")")))) (\xr2.
                       xdo_jp xr2))
               | _ =>
                     CL_StateT_bind (CL_StateT_throw
                          (CL_CheckError_internal
                             (I (CL_Str "structural Nat operation not stored (") ++ CL_Name_render cv.name ++
                                I (CL_Str ")")))) (\xr2.
                     xdo_jp xr2)) in
      if CL_natOpGuardF fe2 cv.name /\ CL_natOpStoredOkF fe2 cv.name then
        xdo_jp1 ()
      else
        CL_StateT_bind (CL_StateT_throw
             (CL_CheckError_notImplemented
                (I (CL_Str "nonstandard structural Nat operation environment (") ++ CL_Name_render cv.name ++
                   I (CL_Str ")")))) (\xr1.
        xdo_jp1 xr1)
    else
      xdo_jp ())) /\
  CL_Cached_checkDeclKindC mode pins (fe:CL_FEnv) (CL_Declaration_thmDecl cv value) =
    CL_StateT_bind (CL_Cached_checkConstantValC mode fe cv F F F) (\xr.
    CL_StateT_bind (CL_Cached_checkThmValCI mode fe cv value) (\ci. CL_StateT_pure (CL_FEnv_push fe ci))) /\
  CL_Cached_checkDeclKindC mode pins (fe:CL_FEnv) (CL_Declaration_opaqueDecl cv value) =
    CL_StateT_bind (CL_Cached_checkConstantValC mode fe cv F T F) (\xr.
    CL_StateT_bind (CL_Cached_checkOpaqueValCI mode fe cv value) (\ci.
    let xdo_jp = (\xr1. CL_StateT_pure (CL_FEnv_push fe ci)) in
    if MEM cv.name CL_reduceOpNames then
      CL_StateT_bind (CL_Cached_checkReducePinC mode fe (CL_FEnv_overlay fe [ci]) cv.name value) (\xr1.
      xdo_jp xr1)
    else
      xdo_jp ())) /\
  CL_Cached_checkDeclKindC mode pins (fe:CL_FEnv) (CL_Declaration_axiomDecl cv) =
    (if cv.name = CL_quotSoundName then
       CL_Cached_checkQuotRecordC fe CL_QuotKind_sound cv
     else
       CL_StateT_bind (CL_Cached_checkConstantValC mode fe cv F F T) (\xr.
       if CL_stdAxiomOkF fe cv then
         CL_StateT_pure (CL_FEnv_push fe (CL_ConstantInfo_axiomInfo cv))
       else if cv.name = CL_trustCompilerName then
         if CL_trustCompilerOkF fe cv then
           CL_StateT_pure (CL_FEnv_push fe (CL_ConstantInfo_axiomInfo cv))
         else
           CL_StateT_throw
             (CL_CheckError_notImplemented
                (I (CL_Str "unsupported Lean.trustCompiler shape (") ++ CL_Name_render cv.name ++
                   I (CL_Str ")")))
       else if cv.name = CL_ofReduceNatName \/ cv.name = CL_ofReduceBoolName then
         if CL_ofReduceAxOkF fe cv then
           CL_StateT_pure (CL_FEnv_push fe (CL_ConstantInfo_axiomInfo cv))
         else
           CL_StateT_throw
             (CL_CheckError_notImplemented
                (I (CL_Str "unsupported compiler-trust axiom environment (") ++ CL_Name_render cv.name ++
                   I (CL_Str ")")))
       else if cv.name = CL_propextName \/ cv.name = CL_choiceName then
         CL_StateT_throw
           (CL_CheckError_notImplemented
              (I (CL_Str "standard axiom shape mismatch (") ++ CL_Name_render cv.name ++ I (CL_Str ")")))
       else if cv.name = CL_sorryAxName then
         CL_StateT_pure fe
       else
         CL_StateT_throw (CL_CheckError_notImplemented (CL_nonStdAxiomMsg cv.name)))) /\
  CL_Cached_checkDeclKindC mode pins (fe:CL_FEnv) (CL_Declaration_indDecl block nP) =
    CL_Cached_checkIndDeclC mode fe block nP /\
  CL_Cached_checkDeclKindC mode pins (fe:CL_FEnv) (CL_Declaration_quotDecl k cv) =
    CL_Cached_checkQuotRecordC fe k cv
End

(* Lean: ConLeche.Cached.checkDeclC  ConLeche/Cached/ParsedC.lean:320-326 *)
Definition CL_Cached_checkDeclC_def:
  CL_Cached_checkDeclC mode pins (fe:CL_FEnv) pd =
    CL_StateT_bind (CL_Cached_checkDeclKindC mode pins fe pd) (\(fe2:CL_FEnv).
    let xdo_jp = (\xr. CL_StateT_pure fe2) in
    if CL_basisNamesOk pd then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw (CL_basisNamesError pd)) (\xr. xdo_jp xr))
End

(* Lean: ConLeche.Cached.checkDeclStepC  ConLeche/Cached/ParsedC.lean:345-349 *)
Definition CL_Cached_checkDeclStepC_def:
  CL_Cached_checkDeclStepC mode pins (fe:CL_FEnv) pd =
    CL_StateT_bind CL_Cached_flushC (\xr. CL_Cached_checkDeclC mode pins fe pd)
End

(* Lean: ConLeche.Cached.declCLabel  ConLeche/Cached/ParsedC.lean:334-343 *)
Definition CL_Cached_declCLabel_def:
  CL_Cached_declCLabel (CL_Declaration_defnDecl cv _ _) = I (CL_Str "def ") ++ CL_Name_render cv.name /\
  CL_Cached_declCLabel (CL_Declaration_thmDecl cv _) = I (CL_Str "theorem ") ++ CL_Name_render cv.name /\
  CL_Cached_declCLabel (CL_Declaration_opaqueDecl cv _) = I (CL_Str "opaque ") ++ CL_Name_render cv.name /\
  CL_Cached_declCLabel (CL_Declaration_axiomDecl cv) = I (CL_Str "axiom ") ++ CL_Name_render cv.name /\
  CL_Cached_declCLabel (CL_Declaration_indDecl b _) =
    I (CL_Str "inductive ") ++
      CL_Name_render
        (CL_Option_getD (OPTION_MAP (\x. CL_ConstantInfo_name x) (CL_List_headQ b)) CL_Name_anonymous) /\
  CL_Cached_declCLabel (CL_Declaration_quotDecl _ cv) = I (CL_Str "quot ") ++ CL_Name_render cv.name
End
