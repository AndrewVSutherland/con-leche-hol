Theory CL3_Kernel_CoreDefs_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3TeleS CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3Triple CLT_Kernel_Level
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.unfoldableHead  Kernel_CoreDefs.lean:127 *)
Definition CL_unfoldableHead_def:
  (CL_unfoldableHead : CL_Env -> CL_Expr -> bool) (env:CL_Env) (e:CL_Expr) <=>
    case CL_Expr_getAppFn e of
      CL_Expr_const n us =>
          (case CL_Env_findQ env n of
             SOME (CL_ConstantInfo_defnInfo cv _ _) => LENGTH us = LENGTH cv.levelParams
           | _ => F)
    | _ => F
End
(* Lean: ConLeche.headHint  Kernel_CoreDefs.lean:142 *)
Definition CL_headHint_def:
  (CL_headHint : CL_Env -> CL_Expr -> CL_ReducibilityHint) (env:CL_Env) (e:CL_Expr) =
    case CL_Expr_getAppFn e of
      CL_Expr_const n _ =>
          (case CL_Env_findQ env n of
             SOME (CL_ConstantInfo_defnInfo _ _ hint) => hint
           | _ => CL_ReducibilityHint_opaque)
    | _ => CL_ReducibilityHint_opaque
End
(* Lean: ConLeche.sameConstHeads  Kernel_CoreDefs.lean:153 *)
Definition CL_sameConstHeads_def:
  ((CL_sameConstHeads : CL_Expr -> CL_Expr -> bool) (CL_Expr_app f1 _) (CL_Expr_app f2 _) <=>
     (case (CL_Expr_getAppFn f1, CL_Expr_getAppFn f2) of
        (CL_Expr_const n1 _, CL_Expr_const n2 _) => n1 = n2
      | (_, _) => F)) /\
  ((CL_sameConstHeads : CL_Expr -> CL_Expr -> bool) _ _ <=> F)
End
(* Lean: ConLeche.natOpGuard  Kernel_CoreDefs.lean:611 *)
Definition CL_natOpGuard_def:
  (CL_natOpGuard : CL_Env -> CL_Name -> bool) (env:CL_Env) (c:CL_Name) <=>
    (CL_natLitSupported env /\ EVERY (\(n:CL_Name). IS_SOME (CL_Env_findQ env n)) (CL_natOpDeps c)) /\
    (if (c = CL_natBeqName \/ c = CL_natBleName) \/ MEM c CL_natDivModNames then
       (case CL_Env_findQ env CL_boolTrueName of
          SOME (ci:CL_ConstantInfo) =>
              NULL (CL_ConstantInfo_toConstantVal ci).levelParams /\
              (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_const CL_boolName []
        | NONE => F) /\
       (case CL_Env_findQ env CL_boolFalseName of
          SOME (ci:CL_ConstantInfo) =>
              NULL (CL_ConstantInfo_toConstantVal ci).levelParams /\
              (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_const CL_boolName []
        | NONE => F)
     else
       T)
End
(* Lean: ConLeche.natOpCod  Kernel_CoreDefs.lean:666 *)
Definition CL_natOpCod_def:
  (CL_natOpCod : CL_Env -> CL_Name -> CL_Expr -> bool) (env:CL_Env) (c:CL_Name) (e:CL_Expr) <=>
    if c = CL_natBeqName \/ c = CL_natBleName then
      e = CL_Expr_const CL_boolName [] /\
      (case CL_Env_findQ env CL_boolName of
         SOME (ci:CL_ConstantInfo) =>
             NULL (CL_ConstantInfo_toConstantVal ci).levelParams /\
             (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_sort (CL_Level_succ CL_Level_zero)
       | NONE => F)
    else
      e = CL_Expr_const CL_natName []
End
(* Lean: ConLeche.natOpTyPinned  Kernel_CoreDefs.lean:678 *)
Definition CL_natOpTyPinned_def:
  (CL_natOpTyPinned : CL_Env -> CL_Name -> CL_Expr -> bool) (env:CL_Env) (c:CL_Name) (ty:CL_Expr) <=>
    if c = CL_natPredName then
      case ty of
        CL_Expr_forallE dom body => dom = CL_Expr_const CL_natName [] /\ CL_natOpCod env c body
      | _ => F
    else
      case ty of
        CL_Expr_forallE dom (CL_Expr_forallE dom2 body) =>
            (dom = CL_Expr_const CL_natName [] /\ dom2 = CL_Expr_const CL_natName []) /\
            CL_natOpCod env c body
      | _ => F
End
(* Lean: ConLeche.natOpStoredOk  Kernel_CoreDefs.lean:695 *)
Definition CL_natOpStoredOk_def:
  (CL_natOpStoredOk : CL_Env -> CL_Name -> bool) (env:CL_Env) (n:CL_Name) <=>
    case CL_Env_findQ env n of
      SOME (CL_ConstantInfo_defnInfo cv _ _) => NULL cv.levelParams /\ CL_natOpTyPinned env n cv.type
    | _ => F
End
(* Lean: ConLeche.etaCtorShape  Kernel_CoreDefs.lean:716 *)
Definition CL_etaCtorShape_def:
  (CL_etaCtorShape : CL_Env -> CL_Expr -> bool) (env:CL_Env) (a:CL_Expr) <=>
    case CL_Expr_getAppFn a of
      CL_Expr_const c _ =>
          (case CL_Env_findQ env c of
             SOME (CL_ConstantInfo_ctorInfo _ cnP cnF _) => LENGTH (CL_Expr_getAppArgs a) = cnP + cnF
           | _ => F)
    | _ => F
End
(* Lean: ConLeche.ctorTarget  Kernel_CoreDefs.lean:754 *)
Definition CL_ctorTarget_def:
  (CL_ctorTarget : CL_Env -> CL_Expr -> CL_Name option) (env:CL_Env) (e:CL_Expr) =
    if CL_Expr_hasFvar e then
      NONE
    else
      case CL_Expr_getAppFn e of
        CL_Expr_const c _ =>
            (case CL_Env_findQ env c of
               SOME (CL_ConstantInfo_ctorInfo _ cnP cnF TT) =>
                   (if TT <> CL_natName /\ LENGTH (CL_Expr_getAppArgs e) = cnP + cnF then
                      case CL_Env_findQ env TT of
                        SOME (CL_ConstantInfo_indInfo _ caps) =>
                            (if caps.neverZero /\ ~caps.eta then SOME c else NONE)
                      | _ => NONE
                    else
                      NONE)
             | _ => NONE)
      | _ => NONE
End
(* Lean: ConLeche.ctorTargetFor  Kernel_CoreDefs.lean:774 *)
Definition CL_ctorTargetFor_def:
  (CL_ctorTargetFor : CL_Env -> bool -> CL_Expr -> CL_Expr -> CL_Name option) (env:CL_Env) (eager:bool)
    (oo:CL_Expr)
    (e:CL_Expr) =
    if eager \/ ~CL_Expr_hasFvar oo then CL_ctorTarget env e else NONE
End
(* Lean: ConLeche.ctorHeadAgainst  Kernel_CoreDefs.lean:781 *)
Definition CL_ctorHeadAgainst_def:
  (CL_ctorHeadAgainst : CL_Env -> CL_Name -> CL_Expr -> bool option) (env:CL_Env) (c:CL_Name) (w:CL_Expr) =
    case CL_Expr_getAppFn w of
      CL_Expr_const d _ =>
          (if d = c then
             SOME T
           else
             case CL_Env_findQ env d of SOME (CL_ConstantInfo_ctorInfo _ _ _ _) => SOME F | _ => NONE)
    | _ => NONE
End
(* Lean: ConLeche.recFireComparands_fst_length  Kernel_CoreDefs.lean:1037 *)
Theorem CL_recFireComparands_fst_length:
  !(rl:CL_RecRule) (cnP:num) (lps:CL_Name list) (us:CL_Level list) (cvjLps:CL_Name list) (args:CL_Expr list) (rP:num).
    LENGTH (FST (CL_recFireComparands rl cnP lps us cvjLps args rP)) = CL_recFireLevelCount rl cvjLps
Proof
  rpt gen_tac >> Cases_on `rl.fire` >>
  simp [CL_recFireComparands_def, CL_recFireLevelCount_def]
QED
