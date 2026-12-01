Theory CLT3_Kernel_DeclCheck
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_StateC CLT3_Kernel_Error CLT3_Kernel_FEnv CLT3_Kernel_Name CLT3_Kernel_StdAxioms CLT3_Kernel_TrustAxioms CLT_Kernel_Basis_Names CLT_Kernel_Basis_Nat CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.typePinStoredF  ConLeche/Kernel/DeclCheck.lean:182-186 *)
Definition CL_typePinStoredF_def:
  CL_typePinStoredF (fe:CL_FEnv) n =
    case CL_FEnv_findQ fe n of
      SOME ci => (CL_ConstantInfo_toConstantVal ci).type
    | NONE => CL_Expr_sort CL_Level_zero
End

(* Lean: ConLeche.natOpCodF  ConLeche/Kernel/DeclCheck.lean:56-64 *)
Definition CL_natOpCodF_def:
  CL_natOpCodF (fe:CL_FEnv) c e <=>
    if c = CL_natBeqName \/ c = CL_natBleName then
      e = CL_Expr_const CL_boolName [] /\
      (case CL_FEnv_findQ fe CL_boolName of
         SOME ci =>
             NULL (CL_ConstantInfo_toConstantVal ci).levelParams /\
             (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_sort (CL_Level_succ CL_Level_zero)
       | NONE => F)
    else
      e = CL_Expr_const CL_natName []
End

(* Lean: ConLeche.natOpTyPinnedF  ConLeche/Kernel/DeclCheck.lean:66-78 *)
Definition CL_natOpTyPinnedF_def:
  CL_natOpTyPinnedF (fe:CL_FEnv) c ty <=>
    if c = CL_natPredName then
      case ty of
        CL_Expr_forallE dom body => dom = CL_Expr_const CL_natName [] /\ CL_natOpCodF fe c body
      | _ => F
    else
      case ty of
        CL_Expr_forallE dom (CL_Expr_forallE dom2 body) =>
            (dom = CL_Expr_const CL_natName [] /\ dom2 = CL_Expr_const CL_natName []) /\
            CL_natOpCodF fe c body
      | _ => F
End

(* Lean: ConLeche.natOpStoredOkF  ConLeche/Kernel/DeclCheck.lean:80-85 *)
Definition CL_natOpStoredOkF_def:
  CL_natOpStoredOkF (fe:CL_FEnv) n <=>
    case CL_FEnv_findQ fe n of
      SOME (CL_ConstantInfo_defnInfo cv _ _) => NULL cv.levelParams /\ CL_natOpTyPinnedF fe n cv.type
    | _ => F
End

(* Lean: ConLeche.divModEnvGuardF  ConLeche/Kernel/DeclCheck.lean:160-169 *)
Definition CL_divModEnvGuardF_def:
  CL_divModEnvGuardF (fe2:CL_FEnv) c <=>
    (((CL_natOpGuardF fe2 c /\ CL_natOpStoredOkF fe2 c) /\ IS_SOME (CL_FEnv_findQ fe2 CL_eqName)) /\
     (case CL_FEnv_findQ fe2 CL_boolTrueName of
        SOME ci => (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_const CL_boolName []
      | NONE => F)) /\
    (case CL_FEnv_findQ fe2 CL_boolFalseName of
       SOME ci => (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_const CL_boolName []
     | NONE => F)
End

(* Lean: ConLeche.installBasisDeclF  ConLeche/Kernel/DeclCheck.lean:245-249 *)
Definition CL_installBasisDeclF_def:
  (CL_installBasisDeclF : CL_FEnv -> CL_ConstantInfo -> CL_Cached_CState -> (CL_CheckError, CL_FEnv # CL_Cached_CState) CL_Except)
    (fe:CL_FEnv)
    ci =
    let xdo_jp = (\xr. CL_StateT_pure (CL_FEnv_push fe ci)) in
    if IS_NONE (CL_FEnv_findQ fe (CL_ConstantInfo_name ci)) then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (I (CL_Str "duplicate declaration ") ++ CL_Name_render (CL_ConstantInfo_name ci)))) (\xr.
      xdo_jp xr)
End

(* Lean: ConLeche.reduceElemOkF  ConLeche/Kernel/DeclCheck.lean:135-144 *)
Definition CL_reduceElemOkF_def:
  CL_reduceElemOkF (fe:CL_FEnv) c <=>
    if c = CL_reduceNatName then
      case CL_FEnv_findQ fe CL_natName of
        SOME (CL_ConstantInfo_indInfo cvN _) =>
            CL_ConstantVal_matchesPin cvN (CL_ConstantInfo_toConstantVal CL_natA)
      | _ => F
    else
      case CL_FEnv_findQ fe CL_boolName of
        SOME (CL_ConstantInfo_indInfo cvB _) => CL_ConstantVal_matchesPin cvB CL_boolCvA
      | _ => F
End

(* Lean: ConLeche.reduceStoredOkF  ConLeche/Kernel/DeclCheck.lean:129-133 *)
Definition CL_reduceStoredOkF_def:
  CL_reduceStoredOkF (fe:CL_FEnv) c <=>
    case CL_FEnv_findQ fe c of
      SOME (CL_ConstantInfo_axiomInfo cvR) => CL_ConstantVal_matchesPin cvR (CL_reduceOpCvA c)
    | _ => F
End

(* Lean: ConLeche.ofReduceAxOkF  ConLeche/Kernel/DeclCheck.lean:146-152 *)
Definition CL_ofReduceAxOkF_def:
  CL_ofReduceAxOkF (fe:CL_FEnv) (cv:CL_ConstantVal) <=>
    let c = CL_ofReduceOp cv.name in
    ((IS_SOME (CL_FEnv_findQ fe CL_eqName) /\ CL_reduceElemOkF fe c) /\ CL_reduceStoredOkF fe c) /\
    CL_ConstantVal_matchesPin cv (CL_ofReducePinA cv.name)
End

(* Lean: ConLeche.stdAxiomOkF  ConLeche/Kernel/DeclCheck.lean:87-117 *)
Definition CL_stdAxiomOkF_def:
  CL_stdAxiomOkF (fe:CL_FEnv) (cv:CL_ConstantVal) <=>
    if cv.name = CL_propextName then
      (((IS_SOME (CL_FEnv_findQ fe CL_eqName) /\
         (case CL_FEnv_findQ fe CL_iffName of
            SOME (CL_ConstantInfo_indInfo cvI _) =>
                CL_ConstantVal_matchesPin cvI (CL_ConstantInfo_toConstantVal CL_iffA)
          | _ => F)) /\
        (case CL_FEnv_findQ fe CL_iffIntroName of
           SOME (CL_ConstantInfo_ctorInfo cvIi (SUC (SUC 0)) (SUC (SUC 0)) _) =>
               CL_ConstantVal_matchesPin cvIi (CL_ConstantInfo_toConstantVal CL_iffIntroA)
         | _ => F)) /\
       (case CL_FEnv_findQ fe CL_iffRecName of
          SOME (CL_ConstantInfo_recInfo cvIr (SUC (SUC (SUC (SUC 0)))) (SUC (SUC (SUC (SUC 0)))) _ _) =>
              CL_ConstantVal_matchesPin cvIr (CL_ConstantInfo_toConstantVal CL_iffRecA)
        | _ => F)) /\
      CL_ConstantVal_matchesPin cv CL_propextA
    else if cv.name = CL_choiceName then
      (((case CL_FEnv_findQ fe CL_nonemptyName of
           SOME (CL_ConstantInfo_indInfo cvN _) =>
               CL_ConstantVal_matchesPin cvN (CL_ConstantInfo_toConstantVal CL_nonemptyA)
         | _ => F) /\
        (case CL_FEnv_findQ fe CL_nonemptyIntroName of
           SOME (CL_ConstantInfo_ctorInfo cvNi (SUC 0) (SUC 0) _) =>
               CL_ConstantVal_matchesPin cvNi (CL_ConstantInfo_toConstantVal CL_nonemptyIntroA)
         | _ => F)) /\
       (case CL_FEnv_findQ fe CL_nonemptyRecName of
          SOME (CL_ConstantInfo_recInfo cvNr (SUC (SUC (SUC 0))) (SUC (SUC (SUC 0))) _ _) =>
              CL_ConstantVal_matchesPin cvNr (CL_ConstantInfo_toConstantVal CL_nonemptyRecA)
        | _ => F)) /\
      CL_ConstantVal_matchesPin cv CL_choiceA
    else
      F
End

(* Lean: ConLeche.trustCompilerOkF  ConLeche/Kernel/DeclCheck.lean:119-127 *)
Definition CL_trustCompilerOkF_def:
  CL_trustCompilerOkF (fe:CL_FEnv) (cv:CL_ConstantVal) <=>
    ((case CL_FEnv_findQ fe CL_trueName of
        SOME (CL_ConstantInfo_indInfo cvT _) => CL_ConstantVal_matchesPin cvT CL_trueCvA
      | _ => F) /\
     (case CL_FEnv_findQ fe CL_trueIntroName of
        SOME (CL_ConstantInfo_ctorInfo cvTi 0 0 _) => CL_ConstantVal_matchesPin cvTi CL_trueIntroCvA
      | _ => F)) /\
    CL_ConstantVal_matchesPin cv CL_trustCompilerA
End
