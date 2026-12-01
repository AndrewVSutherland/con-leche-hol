Theory CL3_Verify_Cached_DiscC3_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_CoreC CLT3_Kernel_Error CLT3_Cached_ExprOpsC CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env
  CLT_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Cached_StateC CLT_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_DiscC3_1 CL3_Verify_Cached_DiscC3_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.mtcKI  Verify_Cached_DiscC3.lean:294 *)
Definition CL_Cached_mtcKI_def:
  (CL_Cached_mtcKI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_RecRule -> CL_ConstantVal -> num -> CL_Name -> CL_Cached_CState -> (CL_CheckError, CL_Cached_MajorView # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (major:CL_Expr)
    (rl:CL_RecRule)
    (cvj:CL_ConstantVal)
    (cnP:num)
    (TT:CL_Name) =
    CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth major) (\(tmaj0:CL_Expr).
    CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tmaj0) (\(tmaj:CL_Expr).
    case CL_Expr_getAppFn tmaj of
      CL_Expr_const T' ust =>
          CL_StateT_bind (CL_StateT_pure (T' = TT)) (\(r:bool).
          if r /\ LENGTH cvj.levelParams = LENGTH ust then
            CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC tmaj)) (\(margs:CL_Expr list).
            if cnP <= LENGTH margs then
              CL_StateT_bind (CL_StateT_pure rl.ctor) (\(ctorI:CL_Name).
              CL_StateT_bind (CL_StateT_pure (CL_Expr_const ctorI ust)) (\(h:CL_Expr).
              CL_StateT_bind (CL_Cached_mkAppNM h (TAKE cnP margs)) (\(fab:CL_Expr).
              CL_StateT_bind (CL_StateT_pure
                   ((CL_Expr_wscopedBC depth fab /\ CL_Expr_looseBVarsBounded 0 fab) /\
                    CL_Expr_leafGuard fab major)) (\(r1:bool).
              if r1 then
                CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth fab) (\(tfab:CL_Expr).
                CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth tmaj tfab) (\(r2:bool).
                if r2 then
                  CL_StateT_bind (CL_Cached_certAtI mode (CL_Cached_proofIrrelI mode fe eager lv depth fab major)) (\(r3:bool).
                  if r3 then
                    CL_StateT_pure (CL_Cached_ctorViewC fe fab)
                  else
                    CL_StateT_pure (CL_Cached_MajorView_stuck major))
                else
                  CL_StateT_pure (CL_Cached_MajorView_stuck major)))
              else
                CL_StateT_pure (CL_Cached_MajorView_stuck major)))))
            else
              CL_StateT_pure (CL_Cached_MajorView_stuck major))
          else
            CL_StateT_pure (CL_Cached_MajorView_stuck major))
    | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major)))
End

(* Lean: ConLeche.Cached.mtcEtaI  Verify_Cached_DiscC3.lean:321 *)
Definition CL_Cached_mtcEtaI_def:
  (CL_Cached_mtcEtaI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Name -> CL_ConstantVal -> CL_IndCaps -> CL_ProjTable -> CL_Cached_CState -> (CL_CheckError, CL_Cached_MajorView # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (major:CL_Expr)
    (TT:CL_Name)
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps)
    (tbl:CL_ProjTable) =
    CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth major) (\(tmaj0:CL_Expr).
    CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tmaj0) (\(tmaj:CL_Expr).
    case CL_Expr_getAppFn tmaj of
      CL_Expr_const T' ust =>
          CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC tmaj)) (\(margs:CL_Expr list).
          CL_StateT_bind (CL_StateT_pure ust) (\(ustL:CL_Level list).
          CL_StateT_bind (CL_StateT_pure (T' = TT)) (\(r:bool).
          if r /\ LENGTH margs = tbl.numParams /\ LENGTH ust = LENGTH cvT.levelParams then
            CL_StateT_bind (CL_Cached_familyNeverZeroI mode fe eager lv cvT caps ustL) (\(r1:bool).
            if r1 then
              CL_StateT_bind (CL_StateT_pure TT) (\(TI:CL_Name).
              CL_StateT_bind (CL_Cached_projNodesI TI major (COUNT_LIST tbl.numFields)) (\(projs:CL_Expr list).
              CL_StateT_bind (CL_StateT_pure tbl.ctor) (\(ctorI:CL_Name).
              CL_StateT_bind (CL_StateT_pure (CL_Expr_const ctorI ust)) (\(h:CL_Expr).
              CL_StateT_bind (CL_Cached_mkAppNM h (margs ++ projs)) (\(fab:CL_Expr).
              CL_StateT_bind (CL_StateT_pure
                   ((CL_Expr_wscopedBC depth fab /\ CL_Expr_looseBVarsBounded 0 fab) /\
                    CL_Expr_leafGuard fab major)) (\(r2:bool).
              if r2 then
                CL_StateT_pure (CL_Cached_ctorViewC fe fab)
              else
                CL_StateT_pure (CL_Cached_MajorView_stuck major)))))))
            else
              CL_StateT_pure (CL_Cached_MajorView_stuck major))
          else
            CL_StateT_pure (CL_Cached_MajorView_stuck major))))
    | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major)))
End

(* Lean: ConLeche.Cached.mtcAndI  Verify_Cached_DiscC3.lean:347 *)
Definition CL_Cached_mtcAndI_def:
  (CL_Cached_mtcAndI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_RecRule -> CL_ConstantVal -> num -> CL_Name -> CL_Cached_CState -> (CL_CheckError, CL_Cached_MajorView # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (major:CL_Expr)
    (rl:CL_RecRule)
    (cvj:CL_ConstantVal)
    (cnP:num)
    (TT:CL_Name) =
    CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth major) (\(tmaj0:CL_Expr).
    CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tmaj0) (\(tmaj:CL_Expr).
    case CL_Expr_getAppFn tmaj of
      CL_Expr_const T' ust =>
          CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC tmaj)) (\(margs:CL_Expr list).
          CL_StateT_bind (CL_StateT_pure (T' = TT)) (\(r:bool).
          if r /\
             LENGTH margs = cnP /\
             LENGTH cvj.levelParams = LENGTH ust /\
             CL_FEnv_andRescueSlotsF fe rl.ctor cnP then
            CL_StateT_bind (CL_StateT_pure TT) (\(TI:CL_Name).
            CL_StateT_bind (CL_Cached_projNodesI TI major [0; 1]) (\(projs:CL_Expr list).
            CL_StateT_bind (CL_StateT_pure rl.ctor) (\(ctorI:CL_Name).
            CL_StateT_bind (CL_StateT_pure (CL_Expr_const ctorI ust)) (\(h:CL_Expr).
            CL_StateT_bind (CL_Cached_mkAppNM h (margs ++ projs)) (\(fab:CL_Expr).
            CL_StateT_bind (CL_StateT_pure
                 ((CL_Expr_wscopedBC depth fab /\ CL_Expr_looseBVarsBounded 0 fab) /\
                  CL_Expr_leafGuard fab major)) (\(r1:bool).
            if r1 then
              CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth fab) (\(tfab:CL_Expr).
              CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth tmaj tfab) (\(r2:bool).
              if r2 then
                CL_StateT_bind (CL_Cached_certAtI mode (CL_Cached_proofIrrelI mode fe eager lv depth fab major)) (\(r3:bool).
                if r3 then
                  CL_StateT_pure (CL_Cached_ctorViewC fe fab)
                else
                  CL_StateT_pure (CL_Cached_MajorView_stuck major))
              else
                CL_StateT_pure (CL_Cached_MajorView_stuck major)))
            else
              CL_StateT_pure (CL_Cached_MajorView_stuck major)))))))
          else
            CL_StateT_pure (CL_Cached_MajorView_stuck major)))
    | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major)))
End

(* Lean: ConLeche.Cached.mtcBodyI  Verify_Cached_DiscC3.lean:376 *)
Definition CL_Cached_mtcBodyI_def:
  (CL_Cached_mtcBodyI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> bool -> CL_RecRule -> CL_ConstantVal -> num -> CL_Name -> CL_ConstantVal -> CL_IndCaps -> CL_Cached_CState -> (CL_CheckError, CL_Cached_MajorView # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (major:CL_Expr)
    (isK:bool)
    (rl:CL_RecRule)
    (cvj:CL_ConstantVal)
    (cnP:num)
    (TT:CL_Name)
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps) =
    if isK then
      CL_Cached_mtcKI mode fe eager lv depth major rl cvj cnP TT
    else
      case CL_etaRescueTableQ (CL_FEnv_findTableQ fe TT) rl.ctor cvj cvT caps of
        SOME (tbl:CL_ProjTable) => CL_Cached_mtcEtaI mode fe eager lv depth major TT cvT caps tbl
      | NONE =>
            (if TT = CL_andName then
               CL_Cached_mtcAndI mode fe eager lv depth major rl cvj cnP TT
             else
               CL_StateT_pure (CL_Cached_MajorView_stuck major))
End

(* Lean: ConLeche.Cached.majorToCtorI_eq  Verify_Cached_DiscC3.lean:387 *)
Theorem CL_Cached_majorToCtorI_eq:
  !(mode:CL_CheckMode) (eager:bool) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(lv:num) (depth:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr).
       CL_Cached_majorToCtorI mode fe eager lv depth recName isK rules major =
         CL_StateT_bind (CL_StateT_pure (CL_Cached_ctorViewC fe major)) (\(v:CL_Cached_MajorView).
         if CL_Cached_MajorView_isCtor v then
           CL_StateT_pure v
         else
           case rules of
             [(rl:CL_RecRule)] =>
                 (case CL_FEnv_findQ fe rl.ctor of
                    SOME (CL_ConstantInfo_ctorInfo cvj cnP _ TT) =>
                        (case CL_FEnv_findQ fe TT of
                           SOME (CL_ConstantInfo_indInfo cvT caps) =>
                               CL_Cached_mtcBodyI mode fe eager lv depth major isK rl cvj cnP TT cvT caps
                         | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major))
                  | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major))
           | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major)))
Proof
  rpt strip_tac >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [CL_Cached_majorToCtorI_def])) >>
  REWRITE_TAC [CL_Cached_mtcBodyI_def, CL_Cached_mtcKI_def,
               CL_Cached_mtcEtaI_def, CL_Cached_mtcAndI_def]
QED

(* Lean: ConLeche.Cached.mtcKCont  Verify_Cached_DiscC3.lean:409 *)
Definition CL_Cached_mtcKCont_CheckM_def:
  (CL_Cached_mtcKCont_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> num -> CL_Expr -> CL_RecRule -> CL_ConstantVal -> num -> CL_Name -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (major:CL_Expr)
    (rl:CL_RecRule)
    (cvj:CL_ConstantVal)
    (cnP:num)
    (TT:CL_Name)
    (tmaj:CL_Expr) =
    case CL_Expr_getAppFn tmaj of
      CL_Expr_const T' ust =>
          (if T' = TT /\ LENGTH cvj.levelParams = LENGTH ust then
             if cnP <= LENGTH (CL_Expr_getAppArgs tmaj) then
               if (CL_Expr_wscopedB depth
                     (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust) (TAKE cnP (CL_Expr_getAppArgs tmaj))) /\
                   CL_Expr_looseBVarsBounded 0
                     (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust) (TAKE cnP (CL_Expr_getAppArgs tmaj)))) /\
                  CL_Cached_leafGuardP
                    (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust) (TAKE cnP (CL_Expr_getAppArgs tmaj)))
                    major then
                 CL_Except_bind (r.inferIO depth
                      (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust) (TAKE cnP (CL_Expr_getAppArgs tmaj)))) (\(tfab:CL_Expr).
                 CL_Except_bind (r.defeq depth tmaj tfab) (\(rd:bool).
                 if rd then
                   CL_Except_bind (CL_Cached_proofIrrelGate_CheckM mode r depth
                        (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust) (TAKE cnP (CL_Expr_getAppArgs tmaj)))
                        major) (\(ok:bool).
                   if ok then
                     CL_Except_ok
                       (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust) (TAKE cnP (CL_Expr_getAppArgs tmaj)))
                   else
                     CL_Except_ok major)
                 else
                   CL_Except_ok major))
               else
                 CL_Except_ok major
             else
               CL_Except_ok major
           else
             CL_Except_ok major)
    | _ => CL_Except_ok major
End

Definition CL_Cached_mtcKCont_FueledM_def:
  (CL_Cached_mtcKCont_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> num -> CL_Expr -> CL_RecRule -> CL_ConstantVal -> num -> CL_Name -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (major:CL_Expr)
    (rl:CL_RecRule)
    (cvj:CL_ConstantVal)
    (cnP:num)
    (TT:CL_Name)
    (tmaj:CL_Expr) =
    case CL_Expr_getAppFn tmaj of
      CL_Expr_const T' ust =>
          (if T' = TT /\ LENGTH cvj.levelParams = LENGTH ust then
             if cnP <= LENGTH (CL_Expr_getAppArgs tmaj) then
               if (CL_Expr_wscopedB depth
                     (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust) (TAKE cnP (CL_Expr_getAppArgs tmaj))) /\
                   CL_Expr_looseBVarsBounded 0
                     (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust) (TAKE cnP (CL_Expr_getAppArgs tmaj)))) /\
                  CL_Cached_leafGuardP
                    (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust) (TAKE cnP (CL_Expr_getAppArgs tmaj)))
                    major then
                 CL_FueledM_bind
                   (r.inferIO depth
                      (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust) (TAKE cnP (CL_Expr_getAppArgs tmaj))))
                   (\(tfab:CL_Expr).
                      CL_FueledM_bind (r.defeq depth tmaj tfab)
                        (\(rd:bool).
                           if rd then
                             CL_FueledM_bind
                               (CL_Cached_proofIrrelGate_FueledM mode r depth
                                  (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                                     (TAKE cnP (CL_Expr_getAppArgs tmaj)))
                                  major)
                               (\(ok:bool).
                                  if ok then
                                    CL_FueledM_pure
                                      (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                                         (TAKE cnP (CL_Expr_getAppArgs tmaj)))
                                  else
                                    CL_FueledM_pure major)
                           else
                             CL_FueledM_pure major))
               else
                 CL_FueledM_pure major
             else
               CL_FueledM_pure major
           else
             CL_FueledM_pure major)
    | _ => CL_FueledM_pure major
End

(* Lean: ConLeche.Cached.mtcEtaCont  Verify_Cached_DiscC3.lean:433 *)
Definition CL_Cached_mtcEtaCont_CheckM_def:
  (CL_Cached_mtcEtaCont_CheckM : CL_CoreFns_CheckM -> num -> CL_Expr -> CL_Name -> CL_ConstantVal -> CL_IndCaps -> CL_ProjTable -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_CheckM)
    (depth:num)
    (major:CL_Expr)
    (TT:CL_Name)
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps)
    (tbl:CL_ProjTable)
    (tmaj:CL_Expr) =
    case CL_Expr_getAppFn tmaj of
      CL_Expr_const T' ust =>
          (if T' = TT /\
              LENGTH (CL_Expr_getAppArgs tmaj) = tbl.numParams /\
              LENGTH ust = LENGTH cvT.levelParams then
             CL_Except_bind (CL_familyNeverZeroAt_CheckM r.whnf cvT caps ust) (\(nz:bool).
             if nz then
               if (CL_Expr_wscopedB depth
                     (CL_Expr_mkAppN (CL_Expr_const tbl.ctor ust)
                        (CL_etaFabArgsE TT (CL_Expr_getAppArgs tmaj) major tbl.numFields)) /\
                   CL_Expr_looseBVarsBounded 0
                     (CL_Expr_mkAppN (CL_Expr_const tbl.ctor ust)
                        (CL_etaFabArgsE TT (CL_Expr_getAppArgs tmaj) major tbl.numFields))) /\
                  CL_Cached_leafGuardP
                    (CL_Expr_mkAppN (CL_Expr_const tbl.ctor ust)
                       (CL_etaFabArgsE TT (CL_Expr_getAppArgs tmaj) major tbl.numFields))
                    major then
                 CL_Except_ok
                   (CL_Expr_mkAppN (CL_Expr_const tbl.ctor ust)
                      (CL_etaFabArgsE TT (CL_Expr_getAppArgs tmaj) major tbl.numFields))
               else
                 CL_Except_ok major
             else
               CL_Except_ok major)
           else
             CL_Except_ok major)
    | _ => CL_Except_ok major
End

Definition CL_Cached_mtcEtaCont_FueledM_def:
  (CL_Cached_mtcEtaCont_FueledM : CL_CoreFns_FueledM -> num -> CL_Expr -> CL_Name -> CL_ConstantVal -> CL_IndCaps -> CL_ProjTable -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_FueledM)
    (depth:num)
    (major:CL_Expr)
    (TT:CL_Name)
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps)
    (tbl:CL_ProjTable)
    (tmaj:CL_Expr) =
    case CL_Expr_getAppFn tmaj of
      CL_Expr_const T' ust =>
          (if T' = TT /\
              LENGTH (CL_Expr_getAppArgs tmaj) = tbl.numParams /\
              LENGTH ust = LENGTH cvT.levelParams then
             CL_FueledM_bind (CL_familyNeverZeroAt_FueledM r.whnf cvT caps ust)
               (\(nz:bool).
                  if nz then
                    if (CL_Expr_wscopedB depth
                          (CL_Expr_mkAppN (CL_Expr_const tbl.ctor ust)
                             (CL_etaFabArgsE TT (CL_Expr_getAppArgs tmaj) major tbl.numFields)) /\
                        CL_Expr_looseBVarsBounded 0
                          (CL_Expr_mkAppN (CL_Expr_const tbl.ctor ust)
                             (CL_etaFabArgsE TT (CL_Expr_getAppArgs tmaj) major tbl.numFields))) /\
                       CL_Cached_leafGuardP
                         (CL_Expr_mkAppN (CL_Expr_const tbl.ctor ust)
                            (CL_etaFabArgsE TT (CL_Expr_getAppArgs tmaj) major tbl.numFields))
                         major then
                      CL_FueledM_pure
                        (CL_Expr_mkAppN (CL_Expr_const tbl.ctor ust)
                           (CL_etaFabArgsE TT (CL_Expr_getAppArgs tmaj) major tbl.numFields))
                    else
                      CL_FueledM_pure major
                  else
                    CL_FueledM_pure major)
           else
             CL_FueledM_pure major)
    | _ => CL_FueledM_pure major
End

(* Lean: ConLeche.Cached.mtcAndCont  Verify_Cached_DiscC3.lean:455 *)
Definition CL_Cached_mtcAndCont_CheckM_def:
  (CL_Cached_mtcAndCont_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> CL_RecRule -> CL_ConstantVal -> num -> CL_Name -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (major:CL_Expr)
    (rl:CL_RecRule)
    (cvj:CL_ConstantVal)
    (cnP:num)
    (TT:CL_Name)
    (tmaj:CL_Expr) =
    case CL_Expr_getAppFn tmaj of
      CL_Expr_const T' ust =>
          (if T' = TT /\
              LENGTH (CL_Expr_getAppArgs tmaj) = cnP /\
              LENGTH cvj.levelParams = LENGTH ust /\
              CL_andRescueSlots env rl.ctor cnP then
             if (CL_Expr_wscopedB depth
                   (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                      (CL_Expr_getAppArgs tmaj ++ [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major])) /\
                 CL_Expr_looseBVarsBounded 0
                   (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                      (CL_Expr_getAppArgs tmaj ++ [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major]))) /\
                CL_Cached_leafGuardP
                  (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                     (CL_Expr_getAppArgs tmaj ++ [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major]))
                  major then
               CL_Except_bind (r.inferIO depth
                    (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                       (CL_Expr_getAppArgs tmaj ++ [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major]))) (\(tfab:CL_Expr).
               CL_Except_bind (r.defeq depth tmaj tfab) (\(rd:bool).
               if rd then
                 CL_Except_bind (CL_Cached_proofIrrelGate_CheckM mode r depth
                      (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                         (CL_Expr_getAppArgs tmaj ++ [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major]))
                      major) (\(ok:bool).
                 if ok then
                   CL_Except_ok
                     (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                        (CL_Expr_getAppArgs tmaj ++ [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major]))
                 else
                   CL_Except_ok major)
               else
                 CL_Except_ok major))
             else
               CL_Except_ok major
           else
             CL_Except_ok major)
    | _ => CL_Except_ok major
End

Definition CL_Cached_mtcAndCont_FueledM_def:
  (CL_Cached_mtcAndCont_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> CL_RecRule -> CL_ConstantVal -> num -> CL_Name -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (major:CL_Expr)
    (rl:CL_RecRule)
    (cvj:CL_ConstantVal)
    (cnP:num)
    (TT:CL_Name)
    (tmaj:CL_Expr) =
    case CL_Expr_getAppFn tmaj of
      CL_Expr_const T' ust =>
          (if T' = TT /\
              LENGTH (CL_Expr_getAppArgs tmaj) = cnP /\
              LENGTH cvj.levelParams = LENGTH ust /\
              CL_andRescueSlots env rl.ctor cnP then
             if (CL_Expr_wscopedB depth
                   (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                      (CL_Expr_getAppArgs tmaj ++ [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major])) /\
                 CL_Expr_looseBVarsBounded 0
                   (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                      (CL_Expr_getAppArgs tmaj ++ [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major]))) /\
                CL_Cached_leafGuardP
                  (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                     (CL_Expr_getAppArgs tmaj ++ [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major]))
                  major then
               CL_FueledM_bind
                 (r.inferIO depth
                    (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                       (CL_Expr_getAppArgs tmaj ++ [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major])))
                 (\(tfab:CL_Expr).
                    CL_FueledM_bind (r.defeq depth tmaj tfab)
                      (\(rd:bool).
                         if rd then
                           CL_FueledM_bind
                             (CL_Cached_proofIrrelGate_FueledM mode r depth
                                (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                                   (CL_Expr_getAppArgs tmaj ++
                                      [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major]))
                                major)
                             (\(ok:bool).
                                if ok then
                                  CL_FueledM_pure
                                    (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                                       (CL_Expr_getAppArgs tmaj ++
                                          [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major]))
                                else
                                  CL_FueledM_pure major)
                         else
                           CL_FueledM_pure major))
             else
               CL_FueledM_pure major
           else
             CL_FueledM_pure major)
    | _ => CL_FueledM_pure major
End

(* Lean: ConLeche.Cached.mtcBodyP  Verify_Cached_DiscC3.lean:486 *)
Definition CL_Cached_mtcBodyP_CheckM_def:
  (CL_Cached_mtcBodyP_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr -> bool -> CL_RecRule -> CL_ConstantVal -> num -> CL_Name -> CL_ConstantVal -> CL_IndCaps -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (major:CL_Expr)
    (isK:bool)
    (rl:CL_RecRule)
    (cvj:CL_ConstantVal)
    (cnP:num)
    (TT:CL_Name)
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps) =
    if isK then
      CL_Except_bind (r.inferIO depth major) (\(tm:CL_Expr).
      CL_Except_bind (r.whnf depth tm) (CL_Cached_mtcKCont_CheckM mode r depth major rl cvj cnP TT))
    else
      case CL_etaRescueTableQ (CL_Env_findTableQ env TT) rl.ctor cvj cvT caps of
        SOME (tbl:CL_ProjTable) =>
            CL_Except_bind (r.inferIO depth major) (\(tm:CL_Expr).
            CL_Except_bind (r.whnf depth tm) (CL_Cached_mtcEtaCont_CheckM r depth major TT cvT caps tbl))
      | NONE =>
            (if TT = CL_andName then
               CL_Except_bind (r.inferIO depth major) (\(tm:CL_Expr).
               CL_Except_bind (r.whnf depth tm)
                 (CL_Cached_mtcAndCont_CheckM mode r env depth major rl cvj cnP TT))
             else
               CL_Except_ok major)
End

Definition CL_Cached_mtcBodyP_FueledM_def:
  (CL_Cached_mtcBodyP_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr -> bool -> CL_RecRule -> CL_ConstantVal -> num -> CL_Name -> CL_ConstantVal -> CL_IndCaps -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (major:CL_Expr)
    (isK:bool)
    (rl:CL_RecRule)
    (cvj:CL_ConstantVal)
    (cnP:num)
    (TT:CL_Name)
    (cvT:CL_ConstantVal)
    (caps:CL_IndCaps) =
    if isK then
      CL_FueledM_bind (r.inferIO depth major)
        (\(tm:CL_Expr).
           CL_FueledM_bind (r.whnf depth tm) (CL_Cached_mtcKCont_FueledM mode r depth major rl cvj cnP TT))
    else
      case CL_etaRescueTableQ (CL_Env_findTableQ env TT) rl.ctor cvj cvT caps of
        SOME (tbl:CL_ProjTable) =>
            CL_FueledM_bind (r.inferIO depth major)
              (\(tm:CL_Expr).
                 CL_FueledM_bind (r.whnf depth tm)
                   (CL_Cached_mtcEtaCont_FueledM r depth major TT cvT caps tbl))
      | NONE =>
            (if TT = CL_andName then
               CL_FueledM_bind (r.inferIO depth major)
                 (\(tm:CL_Expr).
                    CL_FueledM_bind (r.whnf depth tm)
                      (CL_Cached_mtcAndCont_FueledM mode r env depth major rl cvj cnP TT))
             else
               CL_FueledM_pure major)
End

(* Lean: ConLeche.Cached.majorToCtor_eq  Verify_Cached_DiscC3.lean:503 *)
Theorem CL_Cached_majorToCtor_eq_CheckM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_CheckM) (d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr).
    CL_majorToCtor_CheckM mode r env d recName isK rules major =
      (if CL_isCtorApp env major then
         CL_Except_ok major
       else
         case rules of
           [(rl:CL_RecRule)] =>
               (case CL_Env_findQ env rl.ctor of
                  SOME (CL_ConstantInfo_ctorInfo cvj cnP _ TT) =>
                      (case CL_Env_findQ env TT of
                         SOME (CL_ConstantInfo_indInfo cvT caps) =>
                             CL_Cached_mtcBodyP_CheckM mode r env d major isK rl cvj cnP TT cvT caps
                       | _ => CL_Except_ok major)
                | _ => CL_Except_ok major)
         | _ => CL_Except_ok major)
Proof
  let
    fun unfold_cont th =
      let val eq = SPEC_ALL th
          val abs = ABS (rand (lhs (concl eq))) eq
      in TRANS (SYM (ETA_CONV (lhs (concl abs)))) abs end
  in
    rpt gen_tac >>
    REWRITE_TAC ([CL_majorToCtor_CheckM_def, CL_Cached_mtcBodyP_CheckM_def,
                  CL_Cached_leafGuardP_def, CL_Cached_proofIrrelGate_CheckM_def,
                  LET_THM] @
                 map unfold_cont [CL_Cached_mtcKCont_CheckM_def,
                                  CL_Cached_mtcEtaCont_CheckM_def,
                                  CL_Cached_mtcAndCont_CheckM_def]) >>
    CONV_TAC (DEPTH_CONV BETA_CONV) >> simp []
  end
QED

(* Lean: ConLeche.Cached.mtc_isCtor  Verify_Cached_DiscC3.lean:519 *)
Theorem CL_Cached_mtc_isCtor_CheckM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_CheckM) (d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr).
    CL_isCtorApp env major ==>
    CL_majorToCtor_CheckM mode r env d recName isK rules major = CL_Except_ok major
Proof
  simp [Once CL_Cached_majorToCtor_eq_CheckM]
QED

(* Lean: ConLeche.Cached.mtc_body  Verify_Cached_DiscC3.lean:526 *)
Theorem CL_Cached_mtc_body_CheckM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_CheckM) (d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr) (rl:CL_RecRule) (cvj:CL_ConstantVal) (cnP:num) (cnF:num) (TT:CL_Name) (cvT:CL_ConstantVal) (caps:CL_IndCaps).
    ~CL_isCtorApp env major ==>
    rules = [rl] ==>
    CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT) ==>
    CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==>
    CL_majorToCtor_CheckM mode r env d recName isK rules major =
      CL_Cached_mtcBodyP_CheckM mode r env d major isK rl cvj cnP TT cvT caps
Proof
  simp [Once CL_Cached_majorToCtor_eq_CheckM] >> rw []
QED

(* Lean: ConLeche.Cached.mtc_notSingle  Verify_Cached_DiscC3.lean:542 *)
Theorem CL_Cached_mtc_notSingle_CheckM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_CheckM) (d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr).
    ~CL_isCtorApp env major ==>
    (!(rl:CL_RecRule). rules = [rl] ==> F) ==>
    CL_majorToCtor_CheckM mode r env d recName isK rules major = CL_Except_ok major
Proof
  rw [Once CL_Cached_majorToCtor_eq_CheckM] >>
  qspec_then `rules` (DISJ_CASES_THEN2 SUBST_ALL_TAC
    (qx_choosel_then [`rl`, `rest`] SUBST_ALL_TAC)) list_CASES
  >- simp [] >> Cases_on `rest` >> gvs []
QED

(* Lean: ConLeche.Cached.mtc_notCtor  Verify_Cached_DiscC3.lean:547 *)
Theorem CL_Cached_mtc_notCtor_CheckM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_CheckM) (d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr) (rl:CL_RecRule).
    ~CL_isCtorApp env major ==>
    rules = [rl] ==>
    (!(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (TT:CL_Name).
       CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT) ==> F) ==>
    CL_majorToCtor_CheckM mode r env d recName isK rules major = CL_Except_ok major
Proof
  rw [Once CL_Cached_majorToCtor_eq_CheckM] >>
  Cases_on `CL_Env_findQ env rl.ctor` >> gvs [] >>
  BasicProvers.TOP_CASE_TAC >> gvs []
QED

(* Lean: ConLeche.Cached.mtc_notInd  Verify_Cached_DiscC3.lean:555 *)
Theorem CL_Cached_mtc_notInd_CheckM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_CheckM) (d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr) (rl:CL_RecRule) (cvj:CL_ConstantVal) (cnP:num) (cnF:num) (TT:CL_Name).
    ~CL_isCtorApp env major ==>
    rules = [rl] ==>
    CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT) ==>
    (!(cvT:CL_ConstantVal) (caps:CL_IndCaps).
       CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==> F) ==>
    CL_majorToCtor_CheckM mode r env d recName isK rules major = CL_Except_ok major
Proof
  rw [Once CL_Cached_majorToCtor_eq_CheckM] >>
  Cases_on `CL_Env_findQ env TT` >> gvs [] >>
  BasicProvers.TOP_CASE_TAC >> gvs []
QED

(* Lean: ConLeche.Cached.litMajorToCtor_ctorApp  Verify_Cached_DiscC3.lean:568 *)
Theorem CL_Cached_litMajorToCtor_ctorApp_CheckM:
  !(env:CL_Env) (r:CL_CoreFns_CheckM) (d:num) (e:CL_Expr).
    CL_isCtorApp env e ==> CL_litMajorToCtor_CheckM r env d e = CL_Except_ok e
Proof
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_litMajorToCtor_CheckM_def, CL_litToCtorIfNat_def,
        CL_isCtorApp_def, CL_Expr_getAppFn_def]
QED
