Theory CL3_Verify_Cached_DiscC3_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Level CLT_Kernel_ExprOps CLT3_Kernel_Error CLT3_Cached_StateC
  CLT_Kernel_CoreDefs CLT3_Kernel_Env CLT3_Cached_CoreC CLT3_Kernel_FEnv CLT3_Kernel_Core CLT3_Cached_ExprOpsC
  CLT_Kernel_PropRead CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4
  CL3_Verify_Cached_SimCEff_5 CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_8
  CL3_Verify_Cached_SimCEff_9 CL3_Verify_Cached_SimCEff_10 CL3_Verify_Cached_SimCEff_11
  CL3_Verify_Cached_SimCEff_12 CL3_Verify_Cached_SimCEff_13 CL3_Verify_Cached_SimCEff_14
  CL3_Verify_Cached_SimCEff_15 CL3_Verify_Cached_SimCEff_16 CL3_Verify_Cached_SimCEff_17
  CL3_Verify_Cached_SimCEff_18 CL3_Verify_Cached_SimCEff_19 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Cached_DiscC3_1 CL3_Verify_Cached_DiscC3_2 CL3_Verify_Cached_DiscC3_3 CL3_Verify_Cached_DiscC3_4
  CL3_Verify_Cached_DiscC3_5 CL3_Verify_Cached_DiscC3_6 CL3_Verify_Cached_DiscC3_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.ruleBodyOf_some  Verify_Cached_DiscC3.lean:836 *)
Theorem CL_Cached_ruleBodyOf_some:
  !(env:CL_Env) (c:CL_Name) (j:CL_Name) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list) (rl:CL_RecRule).
    CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
    CL_Cached_findRule rules j = SOME rl ==>
    (!(us:CL_Level list).
       CL_Cached_ruleBodyOf env c j us =
         SOME (CL_Expr_instantiateLevelParams cv.levelParams us (CL_Expr_lamBody (rP + rl.nfields) rl.rhs)))
Proof
  rw [CL_Cached_ruleBodyOf_def]
QED

(* Lean: ConLeche.Cached.iotaCertI  Verify_Cached_DiscC3.lean:847 *)
Definition CL_Cached_iotaCertI_def:
  (CL_Cached_iotaCertI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_ConstantVal -> num -> num -> bool -> CL_Level list -> CL_Expr list -> num -> CL_Name -> CL_Name -> CL_Level list -> CL_ConstantVal -> CL_Name -> num -> CL_RecRule -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
    (mode:CL_CheckMode)
    (fe:CL_FEnv)
    (eager:bool)
    (lv:num)
    (depth:num)
    (cv:CL_ConstantVal)
    (mI:num)
    (rP:num)
    (isK:bool)
    (us:CL_Level list)
    (args:CL_Expr list)
    (k:num)
    (cj:CL_Name)
    (cjn:CL_Name)
    (usj:CL_Level list)
    (cvj:CL_ConstantVal)
    (induct:CL_Name)
    (cnP:num)
    (rl:CL_RecRule)
    (margs:CL_Expr list) =
    if CL_iotaNoCert (CL_FEnv_findQ fe) isK induct (CL_recFireLevelCount rl cvj.levelParams) then
      CL_StateT_pure T
    else
      let xdo_jp = (\(cmpLvls:CL_Level list).
               CL_StateT_bind (CL_Cached_iotaCase3I mode fe eager lv (CL_FEnv_findQ fe) isK induct cmpLvls) (\(r:bool).
               if r then
                 CL_StateT_bind (CL_Cached_isEquivListLM usj cmpLvls) (\(oL:bool option).
                 CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") oL) (\(r1:bool).
                 if r1 then
                   CL_StateT_bind (CL_StateT_pure (TAKE k args)) (\(argsL:CL_Expr list).
                   CL_StateT_bind (CL_StateT_pure margs) (\(margsL:CL_Expr list).
                   let xdo_jp = (\(cmpArgs:CL_Expr list).
                            CL_StateT_bind (CL_Cached_defEqListI mode fe eager lv depth (TAKE cnP margsL) cmpArgs) (\(r2:bool).
                            if r2 then
                              CL_StateT_bind (CL_Cached_constTyAtM fe cj cjn usj) (\(tyCtor:CL_Expr).
                              CL_StateT_bind (CL_Cached_iotaCertsFullI mode fe eager lv depth tyCtor margsL) (\(r3:bool).
                              if r3 then
                                CL_Cached_iotaIndexOkI mode fe eager lv depth mI rP cnP tyCtor margsL
                                  (DROP rP (TAKE mI argsL))
                              else
                                CL_StateT_pure F))
                            else
                              CL_StateT_pure F)) in
                   case rl.fire of
                     CL_RecRuleFire_nested _ pins =>
                         CL_StateT_bind (CL_Cached_pinArgsI cv.levelParams us (TAKE rP argsL) (rP - 1) pins) (\(cmpArgs:CL_Expr list).
                         xdo_jp cmpArgs)
                   | CL_RecRuleFire_plain =>
                         CL_StateT_bind (CL_StateT_pure (TAKE cnP argsL)) (\(cmpArgs:CL_Expr list).
                         xdo_jp cmpArgs)
                   | CL_RecRuleFire_levels _ =>
                         CL_StateT_bind (CL_StateT_pure (TAKE cnP argsL)) (\(cmpArgs:CL_Expr list).
                         xdo_jp cmpArgs)))
                 else
                   CL_StateT_pure F))
               else
                 CL_StateT_pure T)) in
      case rl.fire of
        CL_RecRuleFire_nested lvls _ =>
            CL_StateT_bind (CL_Cached_substLevelTreesM cv.levelParams us lvls) (\(cmpLvls:CL_Level list).
            xdo_jp cmpLvls)
      | CL_RecRuleFire_plain =>
            CL_StateT_bind (CL_Cached_substLevelTreesM cv.levelParams us (MAP CL_Level_param cvj.levelParams)) (\(cmpLvls:CL_Level list).
            xdo_jp cmpLvls)
      | CL_RecRuleFire_levels lvls =>
            CL_StateT_bind (CL_Cached_substLevelTreesM cv.levelParams us lvls) (\(cmpLvls:CL_Level list).
            xdo_jp cmpLvls)
End

(* Lean: ConLeche.Cached.iotaCertP  Verify_Cached_DiscC3.lean:883 *)
Definition CL_Cached_iotaCertP_CheckM_def:
  (CL_Cached_iotaCertP_CheckM : CL_CoreFns_CheckM -> CL_Env -> num -> CL_ConstantVal -> num -> num -> bool -> CL_Level list -> CL_Expr list -> CL_Level list -> CL_ConstantVal -> CL_Name -> num -> CL_RecRule -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (cv:CL_ConstantVal)
    (mI:num)
    (rP:num)
    (isK:bool)
    (us:CL_Level list)
    (args:CL_Expr list)
    (usj:CL_Level list)
    (cvj:CL_ConstantVal)
    (induct:CL_Name)
    (cnP:num)
    (rl:CL_RecRule)
    (margs:CL_Expr list) =
    let cmp = CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams args rP in
    CL_Except_bind (CL_iotaCaseAt_CheckM r.whnf (CL_Env_findQ env) isK induct (FST cmp)) (\(r1:bool).
    if r1 then
      CL_Except_bind (CL_liftFueled_CheckM (CL_Str "level comparison") (CL_Level_isEquivList usj (FST cmp))) (\(r2:bool).
      if r2 then
        CL_Except_bind (CL_defEqList_CheckM r env depth (TAKE cnP margs) (SND cmp)) (\(r3:bool).
        if r3 then
          CL_Except_bind (CL_iotaCertsFull_CheckM r env depth
               (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type)
               margs) (\(r4:bool).
          if r4 then
            CL_iotaIndexOk_CheckM r env depth mI rP cnP
              (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type)
              margs
              (DROP rP (TAKE mI args))
          else
            CL_Except_ok F)
        else
          CL_Except_ok F)
      else
        CL_Except_ok F)
    else
      CL_Except_ok T)
End

Definition CL_Cached_iotaCertP_FueledM_def:
  (CL_Cached_iotaCertP_FueledM : CL_CoreFns_FueledM -> CL_Env -> num -> CL_ConstantVal -> num -> num -> bool -> CL_Level list -> CL_Expr list -> CL_Level list -> CL_ConstantVal -> CL_Name -> num -> CL_RecRule -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (cv:CL_ConstantVal)
    (mI:num)
    (rP:num)
    (isK:bool)
    (us:CL_Level list)
    (args:CL_Expr list)
    (usj:CL_Level list)
    (cvj:CL_ConstantVal)
    (induct:CL_Name)
    (cnP:num)
    (rl:CL_RecRule)
    (margs:CL_Expr list) =
    let cmp = CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams args rP in
    CL_FueledM_bind (CL_iotaCaseAt_FueledM r.whnf (CL_Env_findQ env) isK induct (FST cmp))
      (\(r1:bool).
         if r1 then
           CL_FueledM_bind
             (CL_liftFueled_FueledM (CL_Str "level comparison") (CL_Level_isEquivList usj (FST cmp)))
             (\(r2:bool).
                if r2 then
                  CL_FueledM_bind (CL_defEqList_FueledM r env depth (TAKE cnP margs) (SND cmp))
                    (\(r3:bool).
                       if r3 then
                         CL_FueledM_bind
                           (CL_iotaCertsFull_FueledM r env depth
                              (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type)
                              margs)
                           (\(r4:bool).
                              if r4 then
                                CL_iotaIndexOk_FueledM r env depth mI rP cnP
                                  (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type)
                                  margs
                                  (DROP rP (TAKE mI args))
                              else
                                CL_FueledM_pure F)
                       else
                         CL_FueledM_pure F)
                else
                  CL_FueledM_pure F)
         else
           CL_FueledM_pure T)
End

(* Lean: ConLeche.Cached.iotaCertGate  Verify_Cached_DiscC3.lean:903 *)
Definition CL_Cached_iotaCertGate_CheckM_def:
  (CL_Cached_iotaCertGate_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_ConstantVal -> num -> num -> bool -> CL_Level list -> CL_Expr list -> CL_Level list -> CL_ConstantVal -> CL_Name -> num -> CL_RecRule -> CL_Expr list -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (cv:CL_ConstantVal)
    (mI:num)
    (rP:num)
    (isK:bool)
    (us:CL_Level list)
    (args:CL_Expr list)
    (usj:CL_Level list)
    (cvj:CL_ConstantVal)
    (induct:CL_Name)
    (cnP:num)
    (rl:CL_RecRule)
    (margs:CL_Expr list) =
    if CL_CheckMode_verifiedChecks mode then
      CL_Cached_iotaCertP_CheckM r env depth cv mI rP isK us args usj cvj induct cnP rl margs
    else
      CL_Except_ok T
End

Definition CL_Cached_iotaCertGate_FueledM_def:
  (CL_Cached_iotaCertGate_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_ConstantVal -> num -> num -> bool -> CL_Level list -> CL_Expr list -> CL_Level list -> CL_ConstantVal -> CL_Name -> num -> CL_RecRule -> CL_Expr list -> num -> (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (cv:CL_ConstantVal)
    (mI:num)
    (rP:num)
    (isK:bool)
    (us:CL_Level list)
    (args:CL_Expr list)
    (usj:CL_Level list)
    (cvj:CL_ConstantVal)
    (induct:CL_Name)
    (cnP:num)
    (rl:CL_RecRule)
    (margs:CL_Expr list) =
    if CL_CheckMode_verifiedChecks mode then
      CL_Cached_iotaCertP_FueledM r env depth cv mI rP isK us args usj cvj induct cnP rl margs
    else
      CL_FueledM_pure T
End

(* Lean: ConLeche.Cached.iotaRecFire  Verify_Cached_DiscC3.lean:911 *)
Definition CL_Cached_iotaRecFire_CheckM_def:
  (CL_Cached_iotaRecFire_CheckM : CL_ConstantVal -> CL_Level list -> CL_Expr list -> num -> num -> CL_RecRule -> CL_Expr list -> bool -> (CL_CheckError, CL_Expr option) CL_Except)
    (cv:CL_ConstantVal)
    (us:CL_Level list)
    (args:CL_Expr list)
    (rP:num)
    (cnP:num)
    (rl:CL_RecRule)
    (margs:CL_Expr list)
    (ok:bool) =
    if ok then
      CL_Except_ok (SOME (CL_RecRule_iotaReduct rl cv.levelParams us rP (TAKE rP args ++ DROP cnP margs)))
    else
      CL_Except_ok NONE
End

Definition CL_Cached_iotaRecFire_FueledM_def:
  (CL_Cached_iotaRecFire_FueledM : CL_ConstantVal -> CL_Level list -> CL_Expr list -> num -> num -> CL_RecRule -> CL_Expr list -> bool -> num -> (CL_CheckError, CL_Expr option) CL_Except)
    (cv:CL_ConstantVal)
    (us:CL_Level list)
    (args:CL_Expr list)
    (rP:num)
    (cnP:num)
    (rl:CL_RecRule)
    (margs:CL_Expr list)
    (ok:bool) =
    if ok then
      CL_FueledM_pure
        (SOME (CL_RecRule_iotaReduct rl cv.levelParams us rP (TAKE rP args ++ DROP cnP margs)))
    else
      CL_FueledM_pure NONE
End

(* Lean: ConLeche.Cached.iotaRecK  Verify_Cached_DiscC3.lean:919 *)
Definition CL_Cached_iotaRecK_CheckM_def:
  (CL_Cached_iotaRecK_CheckM : CL_CheckMode -> CL_CoreFns_CheckM -> CL_Env -> num -> CL_Expr list -> CL_Level list -> CL_ConstantVal -> num -> num -> bool -> CL_RecRule list -> CL_Expr -> (CL_CheckError, CL_Expr option) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_CheckM)
    (env:CL_Env)
    (depth:num)
    (args:CL_Expr list)
    (us:CL_Level list)
    (cv:CL_ConstantVal)
    (mI:num)
    (rP:num)
    (isK:bool)
    (rules:CL_RecRule list)
    (major:CL_Expr) =
    case CL_Expr_getAppFn major of
      CL_Expr_const cj usj =>
          (case CL_Env_findQ env cj of
             SOME (CL_ConstantInfo_ctorInfo cvj cnP _ induct) =>
                 (case CL_Cached_findRule rules cj of
                    SOME (rl:CL_RecRule) =>
                        (if LENGTH (CL_Expr_getAppArgs major) = cnP + rl.nfields then
                           CL_Except_bind
                             (CL_Cached_iotaCertGate_CheckM mode r env depth cv mI rP isK us args usj cvj
                                induct
                                cnP
                                rl
                                (CL_Expr_getAppArgs major))
                             (CL_Cached_iotaRecFire_CheckM cv us args rP cnP rl (CL_Expr_getAppArgs major))
                         else
                           CL_Except_ok NONE)
                  | NONE => CL_Except_ok NONE)
           | _ => CL_Except_ok NONE)
    | _ => CL_Except_ok NONE
End

Definition CL_Cached_iotaRecK_FueledM_def:
  (CL_Cached_iotaRecK_FueledM : CL_CheckMode -> CL_CoreFns_FueledM -> CL_Env -> num -> CL_Expr list -> CL_Level list -> CL_ConstantVal -> num -> num -> bool -> CL_RecRule list -> CL_Expr -> num -> (CL_CheckError, CL_Expr option) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_FueledM)
    (env:CL_Env)
    (depth:num)
    (args:CL_Expr list)
    (us:CL_Level list)
    (cv:CL_ConstantVal)
    (mI:num)
    (rP:num)
    (isK:bool)
    (rules:CL_RecRule list)
    (major:CL_Expr) =
    case CL_Expr_getAppFn major of
      CL_Expr_const cj usj =>
          (case CL_Env_findQ env cj of
             SOME (CL_ConstantInfo_ctorInfo cvj cnP _ induct) =>
                 (case CL_Cached_findRule rules cj of
                    SOME (rl:CL_RecRule) =>
                        (if LENGTH (CL_Expr_getAppArgs major) = cnP + rl.nfields then
                           CL_FueledM_bind
                             (CL_Cached_iotaCertGate_FueledM mode r env depth cv mI rP isK us args usj cvj
                                induct
                                cnP
                                rl
                                (CL_Expr_getAppArgs major))
                             (CL_Cached_iotaRecFire_FueledM cv us args rP cnP rl (CL_Expr_getAppArgs major))
                         else
                           CL_FueledM_pure NONE)
                  | NONE => CL_FueledM_pure NONE)
           | _ => CL_FueledM_pure NONE)
    | _ => CL_FueledM_pure NONE
End

(* Lean: ConLeche.Cached.iotaRecI_eq  Verify_Cached_DiscC3.lean:938 *)
Theorem CL_Cached_iotaRecI_eq:
  !(mode:CL_CheckMode) (eager:bool) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(lv:num) (depth:num) (c:CL_Name) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list) (args:CL_Expr list).
       CL_Cached_iotaRecI mode fe eager lv depth c us cv mI rP isK rules args =
         (if IS_SOME (CL_Expr_peelPis (mI + 1) cv.type) then
            CL_StateT_bind (CL_Cached_prepareMajorI mode fe eager lv depth c isK rules (CL_Cached_spineArg args mI)) (\(r:CL_Cached_MajorView).
            case r of
              CL_Cached_MajorView_ctor major cj usj cvj cnP _ induct =>
                  (case CL_Cached_findRule rules cj of
                     SOME (rl:CL_RecRule) =>
                         CL_StateT_bind (CL_StateT_pure (CL_Cached_getAppArgsArr major)) (\(margs:CL_Expr list).
                         if LENGTH margs = cnP + rl.nfields then
                           CL_StateT_bind (CL_Cached_certAtI mode
                                (CL_Cached_iotaCertI mode fe eager lv depth cv mI rP isK us args (mI + 1) cj
                                   cj
                                   usj
                                   cvj
                                   induct
                                   cnP
                                   rl
                                   margs)) (\(r1:bool).
                           if r1 then
                             CL_StateT_bind (CL_Cached_ruleBodyAtM fe c cj c cj us) (\(body:CL_Expr).
                             CL_StateT_pure
                               (SOME
                                  (CL_Expr_instantiateRev body
                                     (CL_Cached_iotaVals args (MIN rP (mI + 1)) margs cnP)
                                     0)))
                           else
                             CL_StateT_pure NONE)
                         else
                           CL_StateT_pure NONE)
                   | NONE => CL_StateT_pure NONE)
            | CL_Cached_MajorView_stuck _ => CL_StateT_pure NONE)
          else
            CL_StateT_pure NONE))
Proof
  simp [Once CL_Cached_iotaRecI_def, CL_Cached_findRule_def, CL_Cached_iotaCertI_def]
QED

(* Lean: ConLeche.Cached.iotaRec_eq  Verify_Cached_DiscC3.lean:961 *)
Theorem CL_Cached_iotaRec_eq_CheckM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_CheckM) (env:CL_Env) (depth:num) (e:CL_Expr).
    CL_iotaRec_CheckM mode r env depth e =
      (case CL_Expr_getAppFn e of
         CL_Expr_const c us =>
             (case CL_Env_findQ env c of
                SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) =>
                    (if LENGTH (CL_Expr_getAppArgs e) = mI + 1 /\
                        LENGTH us = LENGTH cv.levelParams /\
                        IS_SOME (CL_Expr_peelPis (mI + 1) cv.type) then
                       CL_Except_bind
                         (CL_prepareMajor_CheckM mode r env depth c isK rules
                            (CL_List_getD (CL_Expr_getAppArgs e) mI (CL_Expr_bvar 0)))
                         (CL_Cached_iotaRecK_CheckM mode r env depth (CL_Expr_getAppArgs e) us cv mI rP isK
                            rules)
                     else
                       CL_Except_ok NONE)
              | _ => CL_Except_ok NONE)
       | _ => CL_Except_ok NONE)
Proof
  let
    fun as_continuation def =
      let val th = SPEC_ALL def
          val arg = rand (lhs (concl th))
      in GEN_ALL (CONV_RULE (LAND_CONV ETA_CONV) (ABS arg th)) end
  in
    simp [CL_iotaRec_CheckM_def,
          as_continuation CL_Cached_iotaRecK_CheckM_def, CL_Cached_findRule_def,
          CL_Cached_iotaCertGate_CheckM_def, CL_Cached_iotaCertP_CheckM_def,
          as_continuation CL_Cached_iotaRecFire_CheckM_def]
  end
QED

(* Lean: ConLeche.Cached.iotaRec_rec  Verify_Cached_DiscC3.lean:983 *)
Theorem CL_Cached_iotaRec_rec_CheckM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_CheckM) (d:num) (isK:bool) (e:CL_Expr) (c:CL_Name) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (rules:CL_RecRule list).
    CL_Expr_getAppFn e = CL_Expr_const c us ==>
    CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
    CL_iotaRec_CheckM mode r env d e =
      (if LENGTH (CL_Expr_getAppArgs e) = mI + 1 /\
          LENGTH us = LENGTH cv.levelParams /\
          IS_SOME (CL_Expr_peelPis (mI + 1) cv.type) then
         CL_Except_bind
           (CL_prepareMajor_CheckM mode r env d c isK rules
              (CL_List_getD (CL_Expr_getAppArgs e) mI (CL_Expr_bvar 0)))
           (CL_Cached_iotaRecK_CheckM mode r env d (CL_Expr_getAppArgs e) us cv mI rP isK rules)
       else
         CL_Except_ok NONE)
Proof
  rw [CL_Cached_iotaRec_eq_CheckM]
QED

(* Lean: ConLeche.Cached.iotaRec_notconst  Verify_Cached_DiscC3.lean:998 *)
Theorem CL_Cached_iotaRec_notconst_CheckM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_CheckM) (d:num) (e:CL_Expr).
    (!(c:CL_Name) (us:CL_Level list). CL_Expr_getAppFn e = CL_Expr_const c us ==> F) ==>
    CL_iotaRec_CheckM mode r env d e = CL_Except_ok NONE
Proof
  rw [CL_Cached_iotaRec_eq_CheckM] >>
  Cases_on `CL_Expr_getAppFn e` >> fs []
QED

(* Lean: ConLeche.Cached.iotaRec_notrec  Verify_Cached_DiscC3.lean:1004 *)
Theorem CL_Cached_iotaRec_notrec_CheckM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_CheckM) (d:num) (e:CL_Expr) (c:CL_Name) (us:CL_Level list).
    CL_Expr_getAppFn e = CL_Expr_const c us ==>
    (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
       CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==> F) ==>
    CL_iotaRec_CheckM mode r env d e = CL_Except_ok NONE
Proof
  rw [CL_Cached_iotaRec_eq_CheckM] >>
  Cases_on `CL_Env_findQ env c` >> fs [] >>
  Cases_on `x` >> fs []
QED

(* Lean: ConLeche.Cached.iotaRecK_ctor  Verify_Cached_DiscC3.lean:1011 *)
Theorem CL_Cached_iotaRecK_ctor_CheckM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_CheckM) (d:num) (isK:bool) (args:CL_Expr list) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (rules:CL_RecRule list) (major:CL_Expr) (cj:CL_Name) (usj:CL_Level list) (cvj:CL_ConstantVal) (nP:num) (nF:num) (induct:CL_Name) (rl:CL_RecRule).
    CL_Expr_getAppFn major = CL_Expr_const cj usj ==>
    CL_Env_findQ env cj = SOME (CL_ConstantInfo_ctorInfo cvj nP nF induct) ==>
    CL_Cached_findRule rules cj = SOME rl ==>
    CL_Cached_iotaRecK_CheckM mode r env d args us cv mI rP isK rules major =
      (if LENGTH (CL_Expr_getAppArgs major) = nP + rl.nfields then
         CL_Except_bind
           (CL_Cached_iotaCertGate_CheckM mode r env d cv mI rP isK us args usj cvj induct nP rl
              (CL_Expr_getAppArgs major))
           (CL_Cached_iotaRecFire_CheckM cv us args rP nP rl (CL_Expr_getAppArgs major))
       else
         CL_Except_ok NONE)
Proof
  rw [CL_Cached_iotaRecK_CheckM_def]
QED

(* Lean: ConLeche.Cached.iotaRecK_norule  Verify_Cached_DiscC3.lean:1045 *)
Theorem CL_Cached_iotaRecK_norule_CheckM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_CheckM) (d:num) (isK:bool) (args:CL_Expr list) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (rules:CL_RecRule list) (major:CL_Expr) (cj:CL_Name) (usj:CL_Level list) (cvj:CL_ConstantVal) (nP:num) (nF:num) (induct:CL_Name).
    CL_Expr_getAppFn major = CL_Expr_const cj usj ==>
    CL_Env_findQ env cj = SOME (CL_ConstantInfo_ctorInfo cvj nP nF induct) ==>
    CL_Cached_findRule rules cj = NONE ==>
    CL_Cached_iotaRecK_CheckM mode r env d args us cv mI rP isK rules major = CL_Except_ok NONE
Proof
  rw [CL_Cached_iotaRecK_CheckM_def]
QED

(* Lean: ConLeche.Cached.iotaRecK_stuck  Verify_Cached_DiscC3.lean:1058 *)
Theorem CL_Cached_iotaRecK_stuck_CheckM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_CheckM) (d:num) (isK:bool) (args:CL_Expr list) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (rules:CL_RecRule list) (major:CL_Expr).
    ~CL_isCtorApp env major ==>
    CL_Cached_iotaRecK_CheckM mode r env d args us cv mI rP isK rules major = CL_Except_ok NONE
Proof
  rw [CL_isCtorApp_def, CL_Cached_iotaRecK_CheckM_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> fs [])
QED

(* Lean: ConLeche.Cached.iotaCertGate_of  Verify_Cached_DiscC3.lean:1074 *)
Theorem CL_Cached_iotaCertGate_of_CheckM:
  !(r:CL_CoreFns_CheckM) (env:CL_Env) (depth:num) (cv:CL_ConstantVal) (mI:num) (rP:num) (us:CL_Level list) (args:CL_Expr list) (usj:CL_Level list) (cvj:CL_ConstantVal) (induct:CL_Name) (cnP:num) (isK:bool) (rl:CL_RecRule) (margs:CL_Expr list).
    CL_Cached_iotaCertGate_CheckM CL_CheckMode_verified r env depth cv mI rP isK us args usj cvj induct cnP
      rl
      margs =
      CL_Cached_iotaCertP_CheckM r env depth cv mI rP isK us args usj cvj induct cnP rl margs
Proof
  simp [CL_Cached_iotaCertGate_CheckM_def, CL_CheckMode_verifiedChecks_def]
QED

(* Lean: ConLeche.Cached.iotaRecFire_true  Verify_Cached_DiscC3.lean:1083 *)
Theorem CL_Cached_iotaRecFire_true_FueledM:
  !(cv:CL_ConstantVal) (us:CL_Level list) (args:CL_Expr list) (rP:num) (cnP:num) (rl:CL_RecRule) (margs:CL_Expr list).
    CL_Cached_iotaRecFire_FueledM cv us args rP cnP rl margs T =
      CL_FueledM_pure
        (SOME (CL_RecRule_iotaReduct rl cv.levelParams us rP (TAKE rP args ++ DROP cnP margs)))
Proof
  simp [CL_Cached_iotaRecFire_FueledM_def]
QED

(* Lean: ConLeche.Cached.iotaRecFire_false  Verify_Cached_DiscC3.lean:1089 *)
Theorem CL_Cached_iotaRecFire_false_FueledM:
  !(cv:CL_ConstantVal) (us:CL_Level list) (args:CL_Expr list) (rP:num) (cnP:num) (rl:CL_RecRule) (margs:CL_Expr list).
    CL_Cached_iotaRecFire_FueledM cv us args rP cnP rl margs F = CL_FueledM_pure NONE
Proof
  simp [CL_Cached_iotaRecFire_FueledM_def]
QED
