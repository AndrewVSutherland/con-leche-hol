Theory CL3_Verify_Cached_DiscC3_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CoreC CLT3_Cached_ExprOpsC CLT3_Cached_StateC
  CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_FEnv CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Kernel_PropRead CLT_Verify_EnvWF CLT_Verify_Shift CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL_T3FEnvOk
  CL_T3TeleS CL_Kernel_Name_1 CL_Verify_Shift_1 CLT_Kernel_PropWhen CL_Verify_InstLevels_1 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3
  CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7
  CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4
  CL3_Verify_Cached_SimCEff_5 CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_8
  CL3_Verify_Cached_SimCEff_9 CL3_Verify_Cached_SimCEff_10 CL3_Verify_Cached_SimCEff_11
  CL3_Verify_Cached_SimCEff_12 CL3_Verify_Cached_SimCEff_13 CL3_Verify_Cached_SimCEff_14
  CL3_Verify_Cached_SimCEff_15 CL3_Verify_Cached_SimCEff_16 CL3_Verify_Cached_SimCEff_17
  CL3_Verify_Cached_SimCEff_18 CL3_Verify_Cached_SimCEff_19 CL3_Verify_Cached_DiscC1_1
  CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5
  CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7 CL3_Verify_Cached_DiscC1_8 CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Cached_DiscC2_1
  CL3_Verify_Cached_DiscC2_2 CL3_Verify_Cached_DiscC2_3 CL3_Verify_Cached_DiscC2_4 CL3_Verify_Cached_DiscC2_5
  CL3_Verify_Cached_DiscC2_6 CL3_Verify_Cached_DiscC2_7 CL3_Verify_Cached_DiscC2_8 CL3_Verify_Cached_DiscC2_9
  CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4
  CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8
  CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12
  CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16
  CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20
  CL3_Verify_Cached_DiscC3_1 CL3_Verify_Cached_DiscC3_2 CL3_Verify_Cached_DiscC3_3
  CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: added instances of ConLeche.Cached.proofIrrelGate *)
Definition CL_Cached_proofIrrelGate_PairM_def:
  (CL_Cached_proofIrrelGate_PairM : CL_CheckMode -> CL_CoreFns_PairM -> num -> CL_Expr -> CL_Expr -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
    (depth:num)
    (a:CL_Expr)
    (b:CL_Expr) =
    if CL_CheckMode_verifiedChecks mode then CL_proofIrrel_PairM r depth a b else CL_PairM_pure T
End

(* Aux: added instances of ConLeche.Cached.proofIrrelGate_of *)
Theorem CL_Cached_proofIrrelGate_of_FueledM:
  !(r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(depth:num) (a:CL_Expr) (b:CL_Expr).
       CL_Cached_proofIrrelGate_FueledM CL_CheckMode_verified r depth a b =
         CL_proofIrrel_FueledM r depth a b)
Proof
  simp [CL_Cached_proofIrrelGate_FueledM_def, CL_CheckMode_verifiedChecks_def]
QED

Theorem CL_Cached_proofIrrelGate_of_PairM:
  !(r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(depth:num) (a:CL_Expr) (b:CL_Expr).
       CL_Cached_proofIrrelGate_PairM CL_CheckMode_verified r depth a b = CL_proofIrrel_PairM r depth a b)
Proof
  simp [CL_Cached_proofIrrelGate_PairM_def, CL_CheckMode_verifiedChecks_def]
QED

(* Aux: added instances of ConLeche.Cached.mtcKCont *)
Definition CL_Cached_mtcKCont_PairM_def:
  (CL_Cached_mtcKCont_PairM : CL_CheckMode -> CL_CoreFns_PairM -> num -> CL_Expr -> CL_RecRule -> CL_ConstantVal -> num -> CL_Name -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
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
                 CL_PairM_bind
                   (r.inferIO depth
                      (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust) (TAKE cnP (CL_Expr_getAppArgs tmaj))))
                   (\(tfab:CL_Expr).
                      CL_PairM_bind (r.defeq depth tmaj tfab)
                        (\(rd:bool).
                           if rd then
                             CL_PairM_bind
                               (CL_Cached_proofIrrelGate_PairM mode r depth
                                  (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                                     (TAKE cnP (CL_Expr_getAppArgs tmaj)))
                                  major)
                               (\(ok:bool).
                                  if ok then
                                    CL_PairM_pure
                                      (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                                         (TAKE cnP (CL_Expr_getAppArgs tmaj)))
                                  else
                                    CL_PairM_pure major)
                           else
                             CL_PairM_pure major))
               else
                 CL_PairM_pure major
             else
               CL_PairM_pure major
           else
             CL_PairM_pure major)
    | _ => CL_PairM_pure major
End

(* Aux: added instances of ConLeche.Cached.mtcEtaCont *)
Definition CL_Cached_mtcEtaCont_PairM_def:
  (CL_Cached_mtcEtaCont_PairM : CL_CoreFns_PairM -> num -> CL_Expr -> CL_Name -> CL_ConstantVal -> CL_IndCaps -> CL_ProjTable -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (r:CL_CoreFns_PairM)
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
             CL_PairM_bind (CL_familyNeverZeroAt_PairM r.whnf cvT caps ust)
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
                      CL_PairM_pure
                        (CL_Expr_mkAppN (CL_Expr_const tbl.ctor ust)
                           (CL_etaFabArgsE TT (CL_Expr_getAppArgs tmaj) major tbl.numFields))
                    else
                      CL_PairM_pure major
                  else
                    CL_PairM_pure major)
           else
             CL_PairM_pure major)
    | _ => CL_PairM_pure major
End

(* Aux: added instances of ConLeche.Cached.mtcAndCont *)
Definition CL_Cached_mtcAndCont_PairM_def:
  (CL_Cached_mtcAndCont_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> CL_RecRule -> CL_ConstantVal -> num -> CL_Name -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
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
               CL_PairM_bind
                 (r.inferIO depth
                    (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                       (CL_Expr_getAppArgs tmaj ++ [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major])))
                 (\(tfab:CL_Expr).
                    CL_PairM_bind (r.defeq depth tmaj tfab)
                      (\(rd:bool).
                         if rd then
                           CL_PairM_bind
                             (CL_Cached_proofIrrelGate_PairM mode r depth
                                (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                                   (CL_Expr_getAppArgs tmaj ++
                                      [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major]))
                                major)
                             (\(ok:bool).
                                if ok then
                                  CL_PairM_pure
                                    (CL_Expr_mkAppN (CL_Expr_const rl.ctor ust)
                                       (CL_Expr_getAppArgs tmaj ++
                                          [CL_Expr_proj TT 0 major; CL_Expr_proj TT 1 major]))
                                else
                                  CL_PairM_pure major)
                         else
                           CL_PairM_pure major))
             else
               CL_PairM_pure major
           else
             CL_PairM_pure major)
    | _ => CL_PairM_pure major
End

(* Aux: added instances of ConLeche.Cached.mtcBodyP *)
Definition CL_Cached_mtcBodyP_PairM_def:
  (CL_Cached_mtcBodyP_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr -> bool -> CL_RecRule -> CL_ConstantVal -> num -> CL_Name -> CL_ConstantVal -> CL_IndCaps -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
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
      CL_PairM_bind (r.inferIO depth major)
        (\(tm:CL_Expr).
           CL_PairM_bind (r.whnf depth tm) (CL_Cached_mtcKCont_PairM mode r depth major rl cvj cnP TT))
    else
      case CL_etaRescueTableQ (CL_Env_findTableQ env TT) rl.ctor cvj cvT caps of
        SOME (tbl:CL_ProjTable) =>
            CL_PairM_bind (r.inferIO depth major)
              (\(tm:CL_Expr).
                 CL_PairM_bind (r.whnf depth tm) (CL_Cached_mtcEtaCont_PairM r depth major TT cvT caps tbl))
      | NONE =>
            (if TT = CL_andName then
               CL_PairM_bind (r.inferIO depth major)
                 (\(tm:CL_Expr).
                    CL_PairM_bind (r.whnf depth tm)
                      (CL_Cached_mtcAndCont_PairM mode r env depth major rl cvj cnP TT))
             else
               CL_PairM_pure major)
End

fun mtc_eta th =
  let val th = SPEC_ALL th
      val arg = rand (lhs (concl th))
  in CONV_RULE (LAND_CONV ETA_CONV) (ABS arg th) end;

(* Aux: added instances of ConLeche.Cached.majorToCtor_eq *)
Theorem CL_Cached_majorToCtor_eq_FueledM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr).
       CL_majorToCtor_FueledM mode r env d recName isK rules major =
         (if CL_isCtorApp env major then
            CL_FueledM_pure major
          else
            case rules of
              [(rl:CL_RecRule)] =>
                  (case CL_Env_findQ env rl.ctor of
                     SOME (CL_ConstantInfo_ctorInfo cvj cnP _ TT) =>
                         (case CL_Env_findQ env TT of
                            SOME (CL_ConstantInfo_indInfo cvT caps) =>
                                CL_Cached_mtcBodyP_FueledM mode r env d major isK rl cvj cnP TT cvT caps
                          | _ => CL_FueledM_pure major)
                   | _ => CL_FueledM_pure major)
            | _ => CL_FueledM_pure major))
Proof
  simp [CL_majorToCtor_FueledM_def, CL_Cached_mtcBodyP_FueledM_def,
    mtc_eta CL_Cached_mtcKCont_FueledM_def, mtc_eta CL_Cached_mtcEtaCont_FueledM_def,
    mtc_eta CL_Cached_mtcAndCont_FueledM_def, CL_Cached_leafGuardP_def,
    CL_Cached_proofIrrelGate_FueledM_def, LET_THM]
QED

Theorem CL_Cached_majorToCtor_eq_PairM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr).
       CL_majorToCtor_PairM mode r env d recName isK rules major =
         (if CL_isCtorApp env major then
            CL_PairM_pure major
          else
            case rules of
              [(rl:CL_RecRule)] =>
                  (case CL_Env_findQ env rl.ctor of
                     SOME (CL_ConstantInfo_ctorInfo cvj cnP _ TT) =>
                         (case CL_Env_findQ env TT of
                            SOME (CL_ConstantInfo_indInfo cvT caps) =>
                                CL_Cached_mtcBodyP_PairM mode r env d major isK rl cvj cnP TT cvT caps
                          | _ => CL_PairM_pure major)
                   | _ => CL_PairM_pure major)
            | _ => CL_PairM_pure major))
Proof
  simp [CL_majorToCtor_PairM_def, CL_Cached_mtcBodyP_PairM_def,
    mtc_eta CL_Cached_mtcKCont_PairM_def, mtc_eta CL_Cached_mtcEtaCont_PairM_def,
    mtc_eta CL_Cached_mtcAndCont_PairM_def, CL_Cached_leafGuardP_def,
    CL_Cached_proofIrrelGate_PairM_def, LET_THM]
QED

(* Aux: added instances of ConLeche.Cached.mtc_isCtor *)
Theorem CL_Cached_mtc_isCtor_FueledM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr).
       CL_isCtorApp env major ==>
       CL_majorToCtor_FueledM mode r env d recName isK rules major = CL_FueledM_pure major)
Proof
  rpt strip_tac >>
  asm_simp_tac (srw_ss()) [CL_Cached_majorToCtor_eq_FueledM] >> fs []
QED

Theorem CL_Cached_mtc_isCtor_PairM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr).
       CL_isCtorApp env major ==>
       CL_majorToCtor_PairM mode r env d recName isK rules major = CL_PairM_pure major)
Proof
  rpt strip_tac >>
  asm_simp_tac (srw_ss()) [CL_Cached_majorToCtor_eq_PairM] >> fs []
QED

(* Aux: added instances of ConLeche.Cached.mtc_body *)
Theorem CL_Cached_mtc_body_FueledM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr) (rl:CL_RecRule) (cvj:CL_ConstantVal) (cnP:num) (cnF:num) (TT:CL_Name) (cvT:CL_ConstantVal) (caps:CL_IndCaps).
       ~CL_isCtorApp env major ==>
       rules = [rl] ==>
       CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT) ==>
       CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==>
       CL_majorToCtor_FueledM mode r env d recName isK rules major =
         CL_Cached_mtcBodyP_FueledM mode r env d major isK rl cvj cnP TT cvT caps)
Proof
  rpt strip_tac >>
  asm_simp_tac (srw_ss()) [CL_Cached_majorToCtor_eq_FueledM] >> fs []
QED

Theorem CL_Cached_mtc_body_PairM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr) (rl:CL_RecRule) (cvj:CL_ConstantVal) (cnP:num) (cnF:num) (TT:CL_Name) (cvT:CL_ConstantVal) (caps:CL_IndCaps).
       ~CL_isCtorApp env major ==>
       rules = [rl] ==>
       CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT) ==>
       CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==>
       CL_majorToCtor_PairM mode r env d recName isK rules major =
         CL_Cached_mtcBodyP_PairM mode r env d major isK rl cvj cnP TT cvT caps)
Proof
  rpt strip_tac >>
  asm_simp_tac (srw_ss()) [CL_Cached_majorToCtor_eq_PairM] >> fs []
QED

(* Aux: added instances of ConLeche.Cached.mtc_notSingle *)
Theorem CL_Cached_mtc_notSingle_FueledM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr).
       ~CL_isCtorApp env major ==>
       (!(rl:CL_RecRule). rules = [rl] ==> F) ==>
       CL_majorToCtor_FueledM mode r env d recName isK rules major = CL_FueledM_pure major)
Proof
  rpt strip_tac >>
  asm_simp_tac (srw_ss()) [CL_Cached_majorToCtor_eq_FueledM] >> Cases_on `rules` >> gvs [] >> Cases_on `t` >> gvs []
QED

Theorem CL_Cached_mtc_notSingle_PairM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr).
       ~CL_isCtorApp env major ==>
       (!(rl:CL_RecRule). rules = [rl] ==> F) ==>
       CL_majorToCtor_PairM mode r env d recName isK rules major = CL_PairM_pure major)
Proof
  rpt strip_tac >>
  asm_simp_tac (srw_ss()) [CL_Cached_majorToCtor_eq_PairM] >> Cases_on `rules` >> gvs [] >> Cases_on `t` >> gvs []
QED

(* Aux: added instances of ConLeche.Cached.mtc_notCtor *)
Theorem CL_Cached_mtc_notCtor_FueledM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr) (rl:CL_RecRule).
       ~CL_isCtorApp env major ==>
       rules = [rl] ==>
       (!(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (TT:CL_Name).
          CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT) ==> F) ==>
       CL_majorToCtor_FueledM mode r env d recName isK rules major = CL_FueledM_pure major)
Proof
  rpt strip_tac >>
  asm_simp_tac (srw_ss()) [CL_Cached_majorToCtor_eq_FueledM] >> Cases_on `CL_Env_findQ env rl.ctor` >> gvs [] >> Cases_on `x` >> gvs []
QED

Theorem CL_Cached_mtc_notCtor_PairM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr) (rl:CL_RecRule).
       ~CL_isCtorApp env major ==>
       rules = [rl] ==>
       (!(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (TT:CL_Name).
          CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT) ==> F) ==>
       CL_majorToCtor_PairM mode r env d recName isK rules major = CL_PairM_pure major)
Proof
  rpt strip_tac >>
  asm_simp_tac (srw_ss()) [CL_Cached_majorToCtor_eq_PairM] >> Cases_on `CL_Env_findQ env rl.ctor` >> gvs [] >> Cases_on `x` >> gvs []
QED

(* Aux: added instances of ConLeche.Cached.mtc_notInd *)
Theorem CL_Cached_mtc_notInd_FueledM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr) (rl:CL_RecRule) (cvj:CL_ConstantVal) (cnP:num) (cnF:num) (TT:CL_Name).
       ~CL_isCtorApp env major ==>
       rules = [rl] ==>
       CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT) ==>
       (!(cvT:CL_ConstantVal) (caps:CL_IndCaps).
          CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==> F) ==>
       CL_majorToCtor_FueledM mode r env d recName isK rules major = CL_FueledM_pure major)
Proof
  rpt strip_tac >>
  asm_simp_tac (srw_ss()) [CL_Cached_majorToCtor_eq_FueledM] >> Cases_on `CL_Env_findQ env TT` >> gvs [] >> Cases_on `x` >> gvs []
QED

Theorem CL_Cached_mtc_notInd_PairM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (major:CL_Expr) (rl:CL_RecRule) (cvj:CL_ConstantVal) (cnP:num) (cnF:num) (TT:CL_Name).
       ~CL_isCtorApp env major ==>
       rules = [rl] ==>
       CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF TT) ==>
       (!(cvT:CL_ConstantVal) (caps:CL_IndCaps).
          CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==> F) ==>
       CL_majorToCtor_PairM mode r env d recName isK rules major = CL_PairM_pure major)
Proof
  rpt strip_tac >>
  asm_simp_tac (srw_ss()) [CL_Cached_majorToCtor_eq_PairM] >> Cases_on `CL_Env_findQ env TT` >> gvs [] >> Cases_on `x` >> gvs []
QED

(* Aux: added instances of ConLeche.Cached.litMajorToCtor_ctorApp *)
Theorem CL_Cached_litMajorToCtor_ctorApp_FueledM:
  !(env:CL_Env) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (e:CL_Expr). CL_isCtorApp env e ==> CL_litMajorToCtor_FueledM r env d e = CL_FueledM_pure e)
Proof
  rpt strip_tac >> Cases_on `e` >>
  gvs [CL_litMajorToCtor_FueledM_def, CL_litToCtorIfNat_def, CL_isCtorApp_def, CL_Expr_getAppFn_def] >>
  Cases_on `l` >> gvs [CL_litMajorToCtor_FueledM_def, CL_litToCtorIfNat_def]
QED

Theorem CL_Cached_litMajorToCtor_ctorApp_PairM:
  !(env:CL_Env) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (e:CL_Expr). CL_isCtorApp env e ==> CL_litMajorToCtor_PairM r env d e = CL_PairM_pure e)
Proof
  rpt strip_tac >> Cases_on `e` >>
  gvs [CL_litMajorToCtor_PairM_def, CL_litToCtorIfNat_def, CL_isCtorApp_def, CL_Expr_getAppFn_def] >>
  Cases_on `l` >> gvs [CL_litMajorToCtor_PairM_def, CL_litToCtorIfNat_def]
QED

Theorem DiscC3_runs_bind_local:
  CL_FueledM_ok x /\ CL_FueledM_ok (k a) /\
  CL_Cached_Runs x a /\ CL_Cached_Runs (k a) b ==>
  CL_Cached_Runs (CL_FueledM_bind x k) b
Proof
  simp [CL_Cached_Runs_def, CL_FueledM_ok_def, CL_FueledM_bind_def] >>
  strip_tac >> rename1 `x f1 = CL_Except_ok a` >>
  rename1 `k a f2 = CL_Except_ok b` >>
  qexists_tac `MAX f1 f2` >> simp [CL_Except_bind_ok] >> qexists_tac `a` >>
  `f1 <= MAX f1 f2` by simp [arithmeticTheory.MAX_LE] >>
  `f2 <= MAX f1 f2` by simp [arithmeticTheory.MAX_LE] >>
  res_tac >> simp []
QED

Theorem DiscC3_runs_bind_pure:
  CL_Cached_Runs x a /\ k a = CL_FueledM_pure b ==>
  CL_Cached_Runs (CL_FueledM_bind x k) b
Proof
  simp [CL_Cached_Runs_def, CL_FueledM_bind_def] >> strip_tac >>
  qexists_tac `FF` >> simp [CL_Except_bind_def, CL_FueledM_pure_def]
QED

Theorem DiscC3_whnf_ok:
  CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d e)
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >> metis_tac [CL_whnf_mono]
QED

Theorem DiscC3_former_whnf_run:
  CL_Cached_SSimC mode eager env f /\ CL_Cached_CSOK mode eager env s /\
  CL_Expr_WScoped d e /\
  CL_Cached_whnfI mode (CL_mkFEnv env) eager f d e s = CL_Except_ok (w,s1) ==>
  CL_Cached_CSOK mode eager env s1 /\
  CL_Cached_Runs ((CL_fueledFns mode eager env).whnf d e) w /\ CL_Expr_WScoped d w
Proof
  metis_tac [SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_SSimC_whnf_spec]
QED

Theorem DiscC3_inferIO_ok:
  CL_FueledM_ok ((CL_fueledFns mode eager env).inferIO d e)
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >> metis_tac [CL_inferTypeIO_mono]
QED

Theorem DiscC3_defeq_ok:
  CL_FueledM_ok ((CL_fueledFns mode eager env).defeq d a b)
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >> metis_tac [CL_isDefEqCore_mono]
QED

Theorem DiscC3_lift_ok:
  CL_FueledM_ok (CL_liftFueled_FueledM what oo)
Proof
  Cases_on `oo` >> simp [CL_liftFueled_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

val disc_ok_simp = simp [DiscC3_inferIO_ok, DiscC3_whnf_ok, DiscC3_defeq_ok,
                        DiscC3_lift_ok, CL_FueledM_ok_pure];
fun disc_ok more = rpt (FIRST
  [simp (more @ [DiscC3_inferIO_ok, DiscC3_whnf_ok, DiscC3_defeq_ok,
                 DiscC3_lift_ok, CL_FueledM_ok_pure]) >> NO_TAC,
   irule CL_FueledM_ok_bind >> conj_tac,
   gen_tac, CHANGED_TAC (simp []), BasicProvers.TOP_CASE_TAC]);

Theorem DiscC3_proofIrrel_ok:
  CL_FueledM_ok (CL_proofIrrel_FueledM (CL_fueledFns mode eager env) d a b)
Proof
  simp [CL_proofIrrel_FueledM_def] >> disc_ok []
QED

Theorem DiscC3_K_ok:
  CL_FueledM_ok
    (CL_Cached_mtcKCont_FueledM CL_CheckMode_verified
      (CL_fueledFns CL_CheckMode_verified eager env) d major rl cvj cnP TT w)
Proof
  simp [CL_Cached_mtcKCont_FueledM_def, CL_Cached_proofIrrelGate_FueledM_def,
        CL_CheckMode_verifiedChecks_def] >> disc_ok [DiscC3_proofIrrel_ok]
QED

val disc_infer_run = SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_SSimC_inferIO_spec;
val disc_defeq_run = SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_SSimC_defeq_spec;
val disc_proofIrrel_run = SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_proofIrrelC_spec;

(* Lean: ConLeche.Cached.mtcKC_spec  Verify_Cached_DiscC3.lean:581 *)
Theorem CL_Cached_mtcKC_spec:
  !(eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC CL_CheckMode_verified eager env f ==>
    (!(d:num) (major:CL_Expr) (rl:CL_RecRule) (cvj:CL_ConstantVal) (cnP:num) (TT:CL_Name) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified eager env s0 ==>
       CL_Expr_WScoped d major ==>
       ~CL_isCtorApp env major ==>
       CL_Triple_CheckCM
         (CL_Cached_mtcKI CL_CheckMode_verified (CL_mkFEnv env) eager f d major rl cvj cnP TT)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Cached_MajorView) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified eager env s' /\
            CL_Cached_Runs
              (CL_FueledM_bind ((CL_fueledFns CL_CheckMode_verified eager env).inferIO d major)
                 (\(tm:CL_Expr).
                    CL_FueledM_bind ((CL_fueledFns CL_CheckMode_verified eager env).whnf d tm)
                      (CL_Cached_mtcKCont_FueledM CL_CheckMode_verified
                         (CL_fueledFns CL_CheckMode_verified eager env)
                         d
                         major
                         rl
                         cvj
                         cnP
                         TT)))
              (CL_Cached_MajorView_expr v) /\
            CL_Cached_MajorView_OK env v /\
            CL_Expr_WScoped d (CL_Cached_MajorView_expr v)))
Proof
  simp [CL_Triple_CheckCM_run, CL_Cached_mtcKI_def] >> rpt gen_tac >>
  disch_tac >> rpt gen_tac >> disch_tac >> disch_tac >> disch_tac >> rpt gen_tac >>
  simp [Once CL_StateT_bind_ok] >>
  disch_then (qx_choose_then `tm` (qx_choose_then `st1` strip_assume_tac)) >>
  drule_all disc_infer_run >> strip_tac >>
  qpat_x_assum `CL_StateT_bind _ _ st1 = _` mp_tac >>
  simp [Once CL_StateT_bind_ok] >>
  disch_then (qx_choose_then `w` (qx_choose_then `st2` strip_assume_tac)) >>
  drule_all DiscC3_former_whnf_run >> strip_tac >>
  `!v. CL_Cached_Runs (CL_Cached_mtcKCont_FueledM CL_CheckMode_verified
     (CL_fueledFns CL_CheckMode_verified eager env) d major rl cvj cnP TT w) v ==>
     CL_Cached_Runs (CL_FueledM_bind
       ((CL_fueledFns CL_CheckMode_verified eager env).inferIO d major)
       (\t. CL_FueledM_bind ((CL_fueledFns CL_CheckMode_verified eager env).whnf d t)
         (CL_Cached_mtcKCont_FueledM CL_CheckMode_verified
           (CL_fueledFns CL_CheckMode_verified eager env) d major rl cvj cnP TT))) v`
    by (gen_tac >> disch_tac >> irule DiscC3_runs_bind_local >> simp [DiscC3_inferIO_ok] >> qexists_tac `tm` >>
        simp [DiscC3_inferIO_ok] >> conj_tac
        >- (irule CL_FueledM_ok_bind >> simp [DiscC3_whnf_ok, DiscC3_K_ok]) >>
        irule DiscC3_runs_bind_local >> simp [DiscC3_whnf_ok] >> qexists_tac `w` >> simp [DiscC3_K_ok]) >>
  `CL_Cached_CSOK CL_CheckMode_verified eager env s' /\
   CL_Cached_Runs (CL_Cached_mtcKCont_FueledM CL_CheckMode_verified
     (CL_fueledFns CL_CheckMode_verified eager env) d major rl cvj cnP TT w)
     (CL_Cached_MajorView_expr v) /\
   CL_Cached_MajorView_OK env v /\ CL_Expr_WScoped d (CL_Cached_MajorView_expr v)`
     suffices_by metis_tac [] >>
  Cases_on `CL_Expr_getAppFn w` >>
  gvs [CL_Cached_mtcKCont_FueledM_def, CL_StateT_bind_pure, CL_StateT_pure_apply,
       CL_Cached_MajorView_expr_def, CL_Cached_MajorView_OK_def, CL_Cached_Runs_pure,
       CL_Expr_getAppArgsC_spec, CL_Cached_mkAppNM_def, CL_Expr_wscopedBC_spec,
       CL_Cached_leafGuard_eq, CL_Cached_certAtI_def, CL_CheckMode_verifiedChecks_def,
       CL_Cached_proofIrrelGate_FueledM_def] >>
  rpt (IF_CASES_TAC >> gvs [CL_StateT_pure_apply, CL_Cached_MajorView_expr_def,
                            CL_Cached_MajorView_OK_def, CL_Cached_Runs_pure]) >>
  qmatch_asmsub_abbrev_tac `CL_Cached_inferI _ _ _ _ T d fab` >>
  `CL_Expr_WScoped d fab` by metis_tac [CL_Expr_WScoped_of_wscopedB] >>
  gvs [Once CL_StateT_bind_ok] >>
  drule_all disc_infer_run >> strip_tac >>
  gvs [Once CL_StateT_bind_ok] >>
  drule_all disc_defeq_run >> strip_tac >>
  rename1 `CL_Cached_Runs (_.defeq d w tfab) eqOK` >>
  Cases_on `eqOK` >> gvs [CL_StateT_pure_apply, CL_Cached_MajorView_expr_def,
                            CL_Cached_MajorView_OK_def] >>
  TRY (gvs [Once CL_StateT_bind_ok] >> drule_all disc_proofIrrel_run >> strip_tac) >>
  TRY (rename1 `CL_Cached_Runs (CL_proofIrrel_FueledM _ _ _ _) prOK` >>
       Cases_on `prOK` >> gvs [CL_StateT_pure_apply, CL_Cached_MajorView_expr_def,
         CL_Cached_MajorView_OK_def, CL_Cached_ctorViewC_OK, CL_Cached_ctorViewC_expr,
         CL_FEnv_ok_mkFEnv]) >>
  irule DiscC3_runs_bind_local >> simp [DiscC3_inferIO_ok] >>
  qexists_tac `tfab` >> simp [] >>
  (conj_tac >- disc_ok [DiscC3_proofIrrel_ok]) >>
  irule DiscC3_runs_bind_local >> simp [DiscC3_defeq_ok] >>
  first_assum (irule_at Any) >> simp [CL_FueledM_ok_pure, CL_Cached_Runs_pure] >>
  (conj_tac >- disc_ok [DiscC3_proofIrrel_ok]) >>
  irule DiscC3_runs_bind_pure >> first_assum (irule_at Any) >> simp []
QED

Theorem DiscC3_former_inst_run:
  CL_Cached_CSOK mode eager env s /\
  CL_Cached_inst1M e v d s = CL_Except_ok (w,s1) ==>
  CL_Cached_CSOK mode eager env s1 /\ w = CL_Expr_instantiate1 e v d
Proof
  metis_tac [SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_inst1M_spec]
QED

Theorem DiscC3_former_loop_ok:
  !n d e. (!d e. CL_FueledM_ok (wh d e)) ==>
          CL_FueledM_ok (CL_formerSortLoop_FueledM wh d n e)
Proof
  Induct >> rw [CL_formerSortLoop_FueledM_def] >>
  irule CL_FueledM_ok_bind >> simp [] >> gen_tac >> Cases_on `a` >>
  simp [CL_FueledM_ok_pure]
QED

(* Lean: ConLeche.Cached.formerSortLoopC_spec  Verify_Cached_DiscC3.lean:595 *)
Theorem CL_Cached_formerSortLoopC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(n:num) (d:num) (e:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d e ==>
       CL_Triple_CheckCM (CL_Cached_formerSortLoopI mode (CL_mkFEnv env) eager f d n e)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Level option) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_formerSortLoop_FueledM (CL_fueledFns mode eager env).whnf d n e) v))
Proof
  rpt gen_tac >> disch_tac >> simp [CL_Triple_CheckCM_run] >>
  Induct >> rpt gen_tac >> disch_tac >> disch_tac >> rpt gen_tac >>
  simp [Once CL_Cached_formerSortLoopI_def, Once CL_StateT_bind_ok,
        CL_formerSortLoop_FueledM_def] >>
  disch_then (qx_choose_then `ww` (qx_choose_then `st` strip_assume_tac)) >>
  drule_all DiscC3_former_whnf_run >> strip_tac >>
  Cases_on `ww` >> gvs [CL_StateT_pure_apply] >>
  TRY (irule DiscC3_runs_bind_pure >> first_assum (irule_at Any) >> simp []) >>
  gvs [CL_StateT_bind_ok, CL_Expr_WScoped_def] >>
  drule_all DiscC3_former_inst_run >> strip_tac >> gvs [] >>
  rename1 `CL_Cached_Runs _ (CL_Expr_forallE dom body)` >>
  qpat_x_assum `!d e s. _` mp_tac >>
  disch_then (qspecl_then [`d + 1`, `CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0`, `s1`] mp_tac) >>
  impl_tac >- simp [] >>
  impl_tac >- (irule CL_Expr_WScoped_instantiate1 >> simp []) >>
  disch_then drule >> strip_tac >>
  simp [] >> irule DiscC3_runs_bind_local >> simp [DiscC3_whnf_ok] >>
  qexists_tac `CL_Expr_forallE dom body` >> simp [DiscC3_whnf_ok] >>
  irule DiscC3_former_loop_ok >> simp [DiscC3_whnf_ok]
QED

(* Lean: ConLeche.Cached.formerNeverZeroC_spec  Verify_Cached_DiscC3.lean:612 *)
Theorem CL_Cached_formerNeverZeroC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(cvT:CL_ConstantVal) (caps:CL_IndCaps) (us:CL_Level list) (s0:CL_Cached_CState).
       ~CL_Expr_hasFvar cvT.type ==>
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Triple_CheckCM (CL_Cached_formerNeverZeroI mode (CL_mkFEnv env) eager f cvT caps us)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_formerNeverZeroAt_FueledM (CL_fueledFns mode eager env).whnf cvT caps us) v))
Proof
  rw [CL_Triple_CheckCM_run, Once CL_Cached_formerNeverZeroI_def,
      CL_formerNeverZeroAt_FueledM_def] >>
  Cases_on `CL_formerResSort cvT.type` >>
  gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  gvs [CL_Cached_instLevelParamsM_def, CL_Expr_instLevelParams_spec,
       CL_StateT_pure_apply, CL_StateT_bind_ok] >>
  `CL_Expr_WScoped 0 (CL_Expr_instantiateLevelParams cvT.levelParams us cvT.type)`
    by simp [CL_Expr_WScoped_of_not_hasFvar, CL_Expr_hasFvar_instantiateLevelParams] >>
  drule_all (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_formerSortLoopC_spec) >>
  strip_tac >> rename1 `CL_Cached_Runs (CL_formerSortLoop_FueledM _ _ _ _) result` >>
  Cases_on `result` >> gvs [CL_StateT_pure_apply] >>
  irule DiscC3_runs_bind_pure >> first_assum (irule_at Any) >> simp []
QED

(* Lean: ConLeche.Cached.familyNeverZeroC_spec  Verify_Cached_DiscC3.lean:624 *)
Theorem CL_Cached_familyNeverZeroC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(cvT:CL_ConstantVal) (caps:CL_IndCaps) (us:CL_Level list) (s0:CL_Cached_CState).
       ~CL_Expr_hasFvar cvT.type ==>
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Triple_CheckCM (CL_Cached_familyNeverZeroI mode (CL_mkFEnv env) eager f cvT caps us)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_familyNeverZeroAt_FueledM (CL_fueledFns mode eager env).whnf cvT caps us) v))
Proof
  rpt strip_tac >> Cases_on `caps.neverZero` >>
  simp [Once CL_Cached_familyNeverZeroI_def, CL_familyNeverZeroAt_FueledM_def,
        CL_Triple_CheckCM_run, CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  rpt strip_tac >>
  drule_all (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_formerNeverZeroC_spec) >>
  simp []
QED
