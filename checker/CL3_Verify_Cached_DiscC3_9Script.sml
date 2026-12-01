Theory CL3_Verify_Cached_DiscC3_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_StateC CLT3_Kernel_Error CLT3_Cached_ExprOpsC CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env
  CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Env CLT3_Cached_CoreC CLT3_Kernel_FEnv CLT_Kernel_CoreDefs
  CLT_Verify_Shift CLT_Verify_EnvWF CLT3_Kernel_Core CLT_Kernel_PropRead CL3_Verify_Cached_OpsC_1
  CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5
  CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9
  CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13
  CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17
  CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20 CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3
  CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5 CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7
  CL3_Verify_Cached_DiscC1_8 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4
  CL3_Verify_Fueled_5 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2
  CL3_Verify_Cached_SimCEff_3 CL3_Verify_Cached_SimCEff_4 CL3_Verify_Cached_SimCEff_5
  CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_7 CL3_Verify_Cached_SimCEff_8
  CL3_Verify_Cached_SimCEff_9 CL3_Verify_Cached_SimCEff_10 CL3_Verify_Cached_SimCEff_11
  CL3_Verify_Cached_SimCEff_12 CL3_Verify_Cached_SimCEff_13 CL3_Verify_Cached_SimCEff_14
  CL3_Verify_Cached_SimCEff_15 CL3_Verify_Cached_SimCEff_16 CL3_Verify_Cached_SimCEff_17
  CL3_Verify_Cached_SimCEff_18 CL3_Verify_Cached_SimCEff_19 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18
  CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_Cached_DiscC3_1 CL3_Verify_Cached_DiscC3_2
  CL3_Verify_Cached_DiscC3_3 CL3_Verify_Cached_DiscC3_4 CL3_Verify_Cached_DiscC3_5 CL3_Verify_Cached_DiscC3_6
  CL3_Verify_Cached_DiscC3_7 CL3_Verify_Cached_DiscC3_8 CL3_Verify_InferLeaves_1 CL3_Verify_Mono_2 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: added instances of ConLeche.Cached.iotaCertP *)
Definition CL_Cached_iotaCertP_PairM_def:
  (CL_Cached_iotaCertP_PairM : CL_CoreFns_PairM -> CL_Env -> num -> CL_ConstantVal -> num -> num -> bool -> CL_Level list -> CL_Expr list -> CL_Level list -> CL_ConstantVal -> CL_Name -> num -> CL_RecRule -> CL_Expr list -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (r:CL_CoreFns_PairM)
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
    CL_PairM_bind (CL_iotaCaseAt_PairM r.whnf (CL_Env_findQ env) isK induct (FST cmp))
      (\(r1:bool).
         if r1 then
           CL_PairM_bind
             (CL_liftFueled_PairM (CL_Str "level comparison") (CL_Level_isEquivList usj (FST cmp)))
             (\(r2:bool).
                if r2 then
                  CL_PairM_bind (CL_defEqList_PairM r env depth (TAKE cnP margs) (SND cmp))
                    (\(r3:bool).
                       if r3 then
                         CL_PairM_bind
                           (CL_iotaCertsFull_PairM r env depth
                              (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type)
                              margs)
                           (\(r4:bool).
                              if r4 then
                                CL_iotaIndexOk_PairM r env depth mI rP cnP
                                  (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type)
                                  margs
                                  (DROP rP (TAKE mI args))
                              else
                                CL_PairM_pure F)
                       else
                         CL_PairM_pure F)
                else
                  CL_PairM_pure F)
         else
           CL_PairM_pure T)
End

(* Aux: added instances of ConLeche.Cached.iotaCertGate *)
Definition CL_Cached_iotaCertGate_PairM_def:
  (CL_Cached_iotaCertGate_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_ConstantVal -> num -> num -> bool -> CL_Level list -> CL_Expr list -> CL_Level list -> CL_ConstantVal -> CL_Name -> num -> CL_RecRule -> CL_Expr list -> (CL_CheckError, bool) CL_Except # (CL_CheckError, bool) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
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
      CL_Cached_iotaCertP_PairM r env depth cv mI rP isK us args usj cvj induct cnP rl margs
    else
      CL_PairM_pure T
End

(* Aux: added instances of ConLeche.Cached.iotaRecFire *)
Definition CL_Cached_iotaRecFire_PairM_def:
  (CL_Cached_iotaRecFire_PairM : CL_ConstantVal -> CL_Level list -> CL_Expr list -> num -> num -> CL_RecRule -> CL_Expr list -> bool -> (CL_CheckError, CL_Expr option) CL_Except # (CL_CheckError, CL_Expr option) CL_Except)
    (cv:CL_ConstantVal)
    (us:CL_Level list)
    (args:CL_Expr list)
    (rP:num)
    (cnP:num)
    (rl:CL_RecRule)
    (margs:CL_Expr list)
    (ok:bool) =
    if ok then
      CL_PairM_pure (SOME (CL_RecRule_iotaReduct rl cv.levelParams us rP (TAKE rP args ++ DROP cnP margs)))
    else
      CL_PairM_pure NONE
End

(* Aux: added instances of ConLeche.Cached.iotaRecK *)
Definition CL_Cached_iotaRecK_PairM_def:
  (CL_Cached_iotaRecK_PairM : CL_CheckMode -> CL_CoreFns_PairM -> CL_Env -> num -> CL_Expr list -> CL_Level list -> CL_ConstantVal -> num -> num -> bool -> CL_RecRule list -> CL_Expr -> (CL_CheckError, CL_Expr option) CL_Except # (CL_CheckError, CL_Expr option) CL_Except)
    (mode:CL_CheckMode)
    (r:CL_CoreFns_PairM)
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
                           CL_PairM_bind
                             (CL_Cached_iotaCertGate_PairM mode r env depth cv mI rP isK us args usj cvj
                                induct
                                cnP
                                rl
                                (CL_Expr_getAppArgs major))
                             (CL_Cached_iotaRecFire_PairM cv us args rP cnP rl (CL_Expr_getAppArgs major))
                         else
                           CL_PairM_pure NONE)
                  | NONE => CL_PairM_pure NONE)
           | _ => CL_PairM_pure NONE)
    | _ => CL_PairM_pure NONE
End

fun disc9_pointfree_last th =
  let val th = SPEC_ALL th
      val x = rand (lhs (concl th))
  in CONV_RULE (LAND_CONV ETA_CONV) (ABS x th) end;

(* Aux: added instances of ConLeche.Cached.iotaRec_eq *)
Theorem CL_Cached_iotaRec_eq_FueledM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (depth:num) (e:CL_Expr).
       CL_iotaRec_FueledM mode r env depth e =
         (case CL_Expr_getAppFn e of
            CL_Expr_const c us =>
                (case CL_Env_findQ env c of
                   SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) =>
                       (if LENGTH (CL_Expr_getAppArgs e) = mI + 1 /\
                           LENGTH us = LENGTH cv.levelParams /\
                           IS_SOME (CL_Expr_peelPis (mI + 1) cv.type) then
                          CL_FueledM_bind
                            (CL_prepareMajor_FueledM mode r env depth c isK rules
                               (CL_List_getD (CL_Expr_getAppArgs e) mI (CL_Expr_bvar 0)))
                            (CL_Cached_iotaRecK_FueledM mode r env depth (CL_Expr_getAppArgs e) us cv mI rP
                               isK
                               rules)
                        else
                          CL_FueledM_pure NONE)
                 | _ => CL_FueledM_pure NONE)
          | _ => CL_FueledM_pure NONE))
Proof
  REWRITE_TAC [CL_iotaRec_FueledM_def, disc9_pointfree_last CL_Cached_iotaRecK_FueledM_def,
      CL_Cached_findRule_def, CL_Cached_iotaCertGate_FueledM_def, CL_Cached_iotaCertP_FueledM_def,
      disc9_pointfree_last CL_Cached_iotaRecFire_FueledM_def, LET_THM] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> simp []
QED

Theorem CL_Cached_iotaRec_eq_PairM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (depth:num) (e:CL_Expr).
       CL_iotaRec_PairM mode r env depth e =
         (case CL_Expr_getAppFn e of
            CL_Expr_const c us =>
                (case CL_Env_findQ env c of
                   SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) =>
                       (if LENGTH (CL_Expr_getAppArgs e) = mI + 1 /\
                           LENGTH us = LENGTH cv.levelParams /\
                           IS_SOME (CL_Expr_peelPis (mI + 1) cv.type) then
                          CL_PairM_bind
                            (CL_prepareMajor_PairM mode r env depth c isK rules
                               (CL_List_getD (CL_Expr_getAppArgs e) mI (CL_Expr_bvar 0)))
                            (CL_Cached_iotaRecK_PairM mode r env depth (CL_Expr_getAppArgs e) us cv mI rP isK
                               rules)
                        else
                          CL_PairM_pure NONE)
                 | _ => CL_PairM_pure NONE)
          | _ => CL_PairM_pure NONE))
Proof
  REWRITE_TAC [CL_iotaRec_PairM_def, disc9_pointfree_last CL_Cached_iotaRecK_PairM_def,
      CL_Cached_findRule_def, CL_Cached_iotaCertGate_PairM_def, CL_Cached_iotaCertP_PairM_def,
      disc9_pointfree_last CL_Cached_iotaRecFire_PairM_def, LET_THM] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> simp []
QED

(* Aux: added instances of ConLeche.Cached.iotaRec_rec *)
Theorem CL_Cached_iotaRec_rec_FueledM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (isK:bool) (e:CL_Expr) (c:CL_Name) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (rules:CL_RecRule list).
       CL_Expr_getAppFn e = CL_Expr_const c us ==>
       CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
       CL_iotaRec_FueledM mode r env d e =
         (if LENGTH (CL_Expr_getAppArgs e) = mI + 1 /\
             LENGTH us = LENGTH cv.levelParams /\
             IS_SOME (CL_Expr_peelPis (mI + 1) cv.type) then
            CL_FueledM_bind
              (CL_prepareMajor_FueledM mode r env d c isK rules
                 (CL_List_getD (CL_Expr_getAppArgs e) mI (CL_Expr_bvar 0)))
              (CL_Cached_iotaRecK_FueledM mode r env d (CL_Expr_getAppArgs e) us cv mI rP isK rules)
          else
            CL_FueledM_pure NONE))
Proof
  rw [CL_Cached_iotaRec_eq_FueledM]
QED

Theorem CL_Cached_iotaRec_rec_PairM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (isK:bool) (e:CL_Expr) (c:CL_Name) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (rules:CL_RecRule list).
       CL_Expr_getAppFn e = CL_Expr_const c us ==>
       CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
       CL_iotaRec_PairM mode r env d e =
         (if LENGTH (CL_Expr_getAppArgs e) = mI + 1 /\
             LENGTH us = LENGTH cv.levelParams /\
             IS_SOME (CL_Expr_peelPis (mI + 1) cv.type) then
            CL_PairM_bind
              (CL_prepareMajor_PairM mode r env d c isK rules
                 (CL_List_getD (CL_Expr_getAppArgs e) mI (CL_Expr_bvar 0)))
              (CL_Cached_iotaRecK_PairM mode r env d (CL_Expr_getAppArgs e) us cv mI rP isK rules)
          else
            CL_PairM_pure NONE))
Proof
  rw [CL_Cached_iotaRec_eq_PairM]
QED

(* Aux: added instances of ConLeche.Cached.iotaRec_notconst *)
Theorem CL_Cached_iotaRec_notconst_FueledM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (e:CL_Expr).
       (!(c:CL_Name) (us:CL_Level list). CL_Expr_getAppFn e = CL_Expr_const c us ==> F) ==>
       CL_iotaRec_FueledM mode r env d e = CL_FueledM_pure NONE)
Proof
  rw [CL_Cached_iotaRec_eq_FueledM] >>
  Cases_on `CL_Expr_getAppFn e` >> gvs [] >> metis_tac []
QED

Theorem CL_Cached_iotaRec_notconst_PairM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (e:CL_Expr).
       (!(c:CL_Name) (us:CL_Level list). CL_Expr_getAppFn e = CL_Expr_const c us ==> F) ==>
       CL_iotaRec_PairM mode r env d e = CL_PairM_pure NONE)
Proof
  rw [CL_Cached_iotaRec_eq_PairM] >>
  Cases_on `CL_Expr_getAppFn e` >> gvs [] >> metis_tac []
QED

(* Aux: added instances of ConLeche.Cached.iotaRec_notrec *)
Theorem CL_Cached_iotaRec_notrec_FueledM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (e:CL_Expr) (c:CL_Name) (us:CL_Level list).
       CL_Expr_getAppFn e = CL_Expr_const c us ==>
       (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==> F) ==>
       CL_iotaRec_FueledM mode r env d e = CL_FueledM_pure NONE)
Proof
  rw [CL_Cached_iotaRec_eq_FueledM] >>
  Cases_on `CL_Env_findQ env c` >> gvs [] >> CASE_TAC >> gvs [] >> metis_tac []
QED

Theorem CL_Cached_iotaRec_notrec_PairM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (e:CL_Expr) (c:CL_Name) (us:CL_Level list).
       CL_Expr_getAppFn e = CL_Expr_const c us ==>
       (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==> F) ==>
       CL_iotaRec_PairM mode r env d e = CL_PairM_pure NONE)
Proof
  rw [CL_Cached_iotaRec_eq_PairM] >>
  Cases_on `CL_Env_findQ env c` >> gvs [] >> CASE_TAC >> gvs [] >> metis_tac []
QED

(* Aux: added instances of ConLeche.Cached.iotaRecK_ctor *)
Theorem CL_Cached_iotaRecK_ctor_FueledM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (isK:bool) (args:CL_Expr list) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (rules:CL_RecRule list) (major:CL_Expr) (cj:CL_Name) (usj:CL_Level list) (cvj:CL_ConstantVal) (nP:num) (nF:num) (induct:CL_Name) (rl:CL_RecRule).
       CL_Expr_getAppFn major = CL_Expr_const cj usj ==>
       CL_Env_findQ env cj = SOME (CL_ConstantInfo_ctorInfo cvj nP nF induct) ==>
       CL_Cached_findRule rules cj = SOME rl ==>
       CL_Cached_iotaRecK_FueledM mode r env d args us cv mI rP isK rules major =
         (if LENGTH (CL_Expr_getAppArgs major) = nP + rl.nfields then
            CL_FueledM_bind
              (CL_Cached_iotaCertGate_FueledM mode r env d cv mI rP isK us args usj cvj induct nP rl
                 (CL_Expr_getAppArgs major))
              (CL_Cached_iotaRecFire_FueledM cv us args rP nP rl (CL_Expr_getAppArgs major))
          else
            CL_FueledM_pure NONE))
Proof
  rw [CL_Cached_iotaRecK_FueledM_def]
QED

Theorem CL_Cached_iotaRecK_ctor_PairM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (isK:bool) (args:CL_Expr list) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (rules:CL_RecRule list) (major:CL_Expr) (cj:CL_Name) (usj:CL_Level list) (cvj:CL_ConstantVal) (nP:num) (nF:num) (induct:CL_Name) (rl:CL_RecRule).
       CL_Expr_getAppFn major = CL_Expr_const cj usj ==>
       CL_Env_findQ env cj = SOME (CL_ConstantInfo_ctorInfo cvj nP nF induct) ==>
       CL_Cached_findRule rules cj = SOME rl ==>
       CL_Cached_iotaRecK_PairM mode r env d args us cv mI rP isK rules major =
         (if LENGTH (CL_Expr_getAppArgs major) = nP + rl.nfields then
            CL_PairM_bind
              (CL_Cached_iotaCertGate_PairM mode r env d cv mI rP isK us args usj cvj induct nP rl
                 (CL_Expr_getAppArgs major))
              (CL_Cached_iotaRecFire_PairM cv us args rP nP rl (CL_Expr_getAppArgs major))
          else
            CL_PairM_pure NONE))
Proof
  rw [CL_Cached_iotaRecK_PairM_def]
QED

(* Aux: added instances of ConLeche.Cached.iotaRecK_norule *)
Theorem CL_Cached_iotaRecK_norule_FueledM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (isK:bool) (args:CL_Expr list) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (rules:CL_RecRule list) (major:CL_Expr) (cj:CL_Name) (usj:CL_Level list) (cvj:CL_ConstantVal) (nP:num) (nF:num) (induct:CL_Name).
       CL_Expr_getAppFn major = CL_Expr_const cj usj ==>
       CL_Env_findQ env cj = SOME (CL_ConstantInfo_ctorInfo cvj nP nF induct) ==>
       CL_Cached_findRule rules cj = NONE ==>
       CL_Cached_iotaRecK_FueledM mode r env d args us cv mI rP isK rules major = CL_FueledM_pure NONE)
Proof
  rw [CL_Cached_iotaRecK_FueledM_def]
QED

Theorem CL_Cached_iotaRecK_norule_PairM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (isK:bool) (args:CL_Expr list) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (rules:CL_RecRule list) (major:CL_Expr) (cj:CL_Name) (usj:CL_Level list) (cvj:CL_ConstantVal) (nP:num) (nF:num) (induct:CL_Name).
       CL_Expr_getAppFn major = CL_Expr_const cj usj ==>
       CL_Env_findQ env cj = SOME (CL_ConstantInfo_ctorInfo cvj nP nF induct) ==>
       CL_Cached_findRule rules cj = NONE ==>
       CL_Cached_iotaRecK_PairM mode r env d args us cv mI rP isK rules major = CL_PairM_pure NONE)
Proof
  rw [CL_Cached_iotaRecK_PairM_def]
QED

(* Aux: added instances of ConLeche.Cached.iotaRecK_stuck *)
Theorem CL_Cached_iotaRecK_stuck_FueledM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (isK:bool) (args:CL_Expr list) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (rules:CL_RecRule list) (major:CL_Expr).
       ~CL_isCtorApp env major ==>
       CL_Cached_iotaRecK_FueledM mode r env d args us cv mI rP isK rules major = CL_FueledM_pure NONE)
Proof
  rw [CL_Cached_iotaRecK_FueledM_def, CL_isCtorApp_def] >>
  Cases_on `CL_Expr_getAppFn major` >> gvs [] >>
  rpt (CASE_TAC >> gvs [])
QED

Theorem CL_Cached_iotaRecK_stuck_PairM:
  !(mode:CL_CheckMode) (env:CL_Env) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (isK:bool) (args:CL_Expr list) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (rules:CL_RecRule list) (major:CL_Expr).
       ~CL_isCtorApp env major ==>
       CL_Cached_iotaRecK_PairM mode r env d args us cv mI rP isK rules major = CL_PairM_pure NONE)
Proof
  rw [CL_Cached_iotaRecK_PairM_def, CL_isCtorApp_def] >>
  Cases_on `CL_Expr_getAppFn major` >> gvs [] >>
  rpt (CASE_TAC >> gvs [])
QED

(* Aux: added instances of ConLeche.Cached.iotaCertGate_of *)
Theorem CL_Cached_iotaCertGate_of_FueledM:
  !(r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (depth:num) (cv:CL_ConstantVal) (mI:num) (rP:num) (us:CL_Level list) (args:CL_Expr list) (usj:CL_Level list) (cvj:CL_ConstantVal) (induct:CL_Name) (cnP:num) (isK:bool) (rl:CL_RecRule) (margs:CL_Expr list).
       CL_Cached_iotaCertGate_FueledM CL_CheckMode_verified r env depth cv mI rP isK us args usj cvj induct
         cnP
         rl
         margs =
         CL_Cached_iotaCertP_FueledM r env depth cv mI rP isK us args usj cvj induct cnP rl margs)
Proof
  rw [CL_Cached_iotaCertGate_FueledM_def, CL_CheckMode_verifiedChecks_def]
QED

Theorem CL_Cached_iotaCertGate_of_PairM:
  !(r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (depth:num) (cv:CL_ConstantVal) (mI:num) (rP:num) (us:CL_Level list) (args:CL_Expr list) (usj:CL_Level list) (cvj:CL_ConstantVal) (induct:CL_Name) (cnP:num) (isK:bool) (rl:CL_RecRule) (margs:CL_Expr list).
       CL_Cached_iotaCertGate_PairM CL_CheckMode_verified r env depth cv mI rP isK us args usj cvj induct
         cnP
         rl
         margs =
         CL_Cached_iotaCertP_PairM r env depth cv mI rP isK us args usj cvj induct cnP rl margs)
Proof
  rw [CL_Cached_iotaCertGate_PairM_def, CL_CheckMode_verifiedChecks_def]
QED

Theorem disc9_pinArgs_pure[local]:
  !ps. CL_Cached_pinArgsI lps us args t ps =
       CL_StateT_pure (MAP (CL_Cached_pinInst lps us args t) ps)
Proof
  Induct >> simp [CL_Cached_pinArgsI_def, CL_StateT_bind_pure,
        CL_Cached_instLevelParamsM_def, CL_Cached_instSpineM_def,
        CL_Expr_instLevelParams_spec, CL_Expr_instSpineC_spec, CL_Cached_pinInst_def]
QED

(* Lean: ConLeche.Cached.pinArgsC_spec  Verify_Cached_DiscC3.lean:1097 *)
Theorem CL_Cached_pinArgsC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (lps:CL_Name list) (us:CL_Level list) (ps:CL_Expr list) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    (!(args:CL_Expr list) (t:num).
       CL_Triple_CheckCM (CL_Cached_pinArgsI lps us args t ps) (\(s:CL_Cached_CState). s = s0)
         (\(rs:CL_Expr list) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\ rs = MAP (CL_Cached_pinInst lps us args t) ps))
Proof
  rw [CL_Triple_CheckCM_run, disc9_pinArgs_pure, CL_StateT_pure_apply]
QED

fun disc9_use th =
  drule_all_then strip_assume_tac
    (SIMP_RULE bool_ss [CL_Triple_CheckCM_run, GSYM RIGHT_FORALL_IMP_THM,
                        AND_IMP_INTRO] th);

(* Lean: ConLeche.Cached.iotaIndexOkC_spec  Verify_Cached_DiscC3.lean:1113 *)
Theorem CL_Cached_iotaIndexOkC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (mI:num) (rP:num) (cnP:num) (ty:CL_Expr) (margs:CL_Expr list) (idx:CL_Expr list) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d ty ==>
       CL_Cached_AllWS d margs ==>
       CL_Cached_AllWS d idx ==>
       CL_Triple_CheckCM (CL_Cached_iotaIndexOkI mode (CL_mkFEnv env) eager f d mI rP cnP ty margs idx)
         (\(s:CL_Cached_CState). s = s0)
         (\(b:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs
              (CL_iotaIndexOk_FueledM (CL_fueledFns mode eager env) env d mI rP cnP ty margs idx)
              b))
Proof
  rw [CL_Triple_CheckCM_run] >>
  gvs [Once CL_Cached_iotaIndexOkI_def, CL_iotaIndexOk_FueledM_def] >>
  Cases_on `mI = rP` >> gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  gvs [Once CL_StateT_bind_ok] >>
  disc9_use CL_Cached_piResidualM_spec >>
  Cases_on `CL_piResidual ty margs` >>
  gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq, CL_StateT_bind_pure,
       CL_Expr_getAppArgsC_spec] >>
  `CL_Cached_AllWS d (DROP cnP (CL_Expr_getAppArgs x))` by
    (irule CL_Cached_AllWS_drop >> irule CL_Cached_allWS_getAppArgs >>
     fs [CL_Cached_AllWS_def] >> metis_tac [CL_piResidual_WScoped]) >>
  disc9_use CL_Cached_defEqListC_spec >> simp []
QED

(* Lean: ConLeche.Cached.iotaCase3C_spec  Verify_Cached_DiscC3.lean:1125 *)
Theorem CL_Cached_iotaCase3C_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(isK:bool) (induct:CL_Name) (us:CL_Level list) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Triple_CheckCM
         (CL_Cached_iotaCase3I mode (CL_mkFEnv env) eager f (CL_FEnv_findQ (CL_mkFEnv env)) isK induct us)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs
              (CL_iotaCase3At_FueledM (CL_fueledFns mode eager env).whnf (CL_Env_findQ env) isK induct us)
              v))
Proof
  rw [CL_Triple_CheckCM_run, CL_Cached_mkFEnv_find_fun] >>
  gvs [Once CL_Cached_iotaCase3I_def, CL_iotaCase3At_FueledM_def] >>
  Cases_on `isK` >> gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  Cases_on `CL_ctorFamily (CL_Env_findQ env) induct` >>
  gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  PairCases_on `x` >> gvs [] >>
  Cases_on `LENGTH x0.levelParams = LENGTH us` >>
  gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq, Once CL_StateT_bind_ok] >>
  `~CL_Expr_hasFvar x0.type` by
    (fs [CL_ctorFamily_def] >> rpt (BasicProvers.FULL_CASE_TAC >> gvs []) >>
     metis_tac [CL_Cached_EnvWF_indTy_closed]) >>
  disc9_use CL_Cached_formerNeverZeroC_spec >>
  gvs [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_FueledM_pure_def,
       CL_Except_bind_ok, CL_StateT_pure_apply] >> metis_tac []
QED

Theorem disc9_fueled_fns_ok[local]:
  (!c d e. CL_FueledM_ok ((CL_fueledFns mode eager env).whnfCore c d e)) /\
  (!d e. CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d e)) /\
  (!d e. CL_FueledM_ok ((CL_fueledFns mode eager env).infer d e)) /\
  (!d a b. CL_FueledM_ok ((CL_fueledFns mode eager env).defeq d a b)) /\
  (!d a b. CL_FueledM_ok ((CL_fueledFns mode eager env).defeqE d a b)) /\
  (!d e. CL_FueledM_ok ((CL_fueledFns mode eager env).inferIO d e))
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >> rpt (conj_tac ORELSE strip_tac) >>
  TRY (FIRST (map (fn th => irule th >> qexists_tac `f` >> simp [] >> NO_TAC)
    [CL_whnfCore_mono, CL_whnf_mono, CL_inferTypeCore_mono,
     CL_isDefEqCore_mono, CL_inferTypeIO_mono])) >>
  qspecl_then [`mode`,`eager`,`env`,`f`,`f'`] mp_tac CL_pureFns_mono >>
  simp [CL_FnsRefines_def, CL3_Verify_PairM_1Theory.CL_FnsRel_PairM_def, CL_PairM_ok_def] >> metis_tac []
QED

Theorem disc9_defEqList_ok[local]:
  !as bs. CL_FueledM_ok (CL_defEqList_FueledM (CL_fueledFns mode eager env) env d as bs)
Proof
  Induct_on `as` >> rpt gen_tac >> Cases_on `bs` >> simp [CL_defEqList_FueledM_def, CL_FueledM_ok_pure] >>
  rpt gen_tac >> irule CL_FueledM_ok_bind >>
  simp [disc9_fueled_fns_ok, CL_FueledM_ok_pure] >> Cases >>
  simp [CL_FueledM_ok_pure]
QED

Theorem disc9_iotaCertsFull_ok[local]:
  !args ty. CL_FueledM_ok (CL_iotaCertsFull_FueledM (CL_fueledFns mode eager env) env d ty args)
Proof
  Induct_on `args` >> rpt gen_tac >> Cases_on `ty` >> simp [CL_iotaCertsFull_FueledM_def, CL_FueledM_ok_pure] >>
  rpt gen_tac >> irule CL_FueledM_ok_bind >> simp [disc9_fueled_fns_ok] >>
  gen_tac >> irule CL_FueledM_ok_bind >> simp [disc9_fueled_fns_ok] >>
  Cases >> simp [CL_FueledM_ok_pure]
QED

Theorem disc9_formerSortLoop_ok[local]:
  !n d e. CL_FueledM_ok (CL_formerSortLoop_FueledM (CL_fueledFns mode eager env).whnf d n e)
Proof
  Induct >> simp [CL_formerSortLoop_FueledM_def] >> rpt gen_tac >>
  irule CL_FueledM_ok_bind >> simp [disc9_fueled_fns_ok] >>
  Cases >> simp [CL_FueledM_ok_pure]
QED

Theorem disc9_iotaCase3_ok[local]:
  CL_FueledM_ok (CL_iotaCase3At_FueledM (CL_fueledFns mode eager env).whnf (CL_Env_findQ env) isK induct us)
Proof
  simp [CL_iotaCase3At_FueledM_def] >> Cases_on `isK` >> simp [CL_FueledM_ok_pure] >>
  Cases_on `CL_ctorFamily (CL_Env_findQ env) induct` >> simp [CL_FueledM_ok_pure] >>
  PairCases_on `x` >> simp [] >> IF_CASES_TAC >> simp [CL_FueledM_ok_pure] >>
  irule CL_FueledM_ok_bind >> simp [CL_formerNeverZeroAt_FueledM_def] >> conj_tac
  >- (Cases >> simp [CL_FueledM_ok_pure]) >>
  Cases_on `CL_formerResSort x0.type` >> simp [CL_FueledM_ok_pure] >>
  irule CL_FueledM_ok_bind >> simp [disc9_formerSortLoop_ok] >> Cases >> simp [CL_FueledM_ok_pure]
QED

Theorem disc9_runs_bind_mono[local]:
  !a. CL_FueledM_ok x /\ CL_FueledM_ok (k a) /\
  CL_Cached_Runs x a /\ CL_Cached_Runs (k a) b ==>
  CL_Cached_Runs (CL_FueledM_bind x k) b
Proof
  rw [CL_Cached_Runs_def, CL_FueledM_ok_def, CL_FueledM_bind_def, CL_Except_bind_ok] >>
  rename1 `x ff = CL_Except_ok a` >> rename1 `k a gg = CL_Except_ok b` >>
  qexistsl_tac [`MAX ff gg`, `a`] >> conj_tac
  >- (first_assum irule >> simp [MAX_LE] >> qexists_tac `ff` >> simp [MAX_LE])
  >- (first_assum irule >> simp [MAX_LE] >> qexists_tac `gg` >> simp [MAX_LE])
QED

Theorem disc9_fueled_pure_bind[local]:
  CL_FueledM_bind (CL_FueledM_pure a) k = k a
Proof
  simp [FUN_EQ_THM, CL_FueledM_bind_def, CL_FueledM_pure_def, CL_Except_bind_simps]
QED

Theorem disc9_iotaIndex_ok[local]:
  CL_FueledM_ok (CL_iotaIndexOk_FueledM (CL_fueledFns mode eager env) env d mI rP cnP ty margs idx)
Proof
  simp [CL_iotaIndexOk_FueledM_def] >> IF_CASES_TAC >> simp [CL_FueledM_ok_pure] >>
  CASE_TAC >> simp [CL_FueledM_ok_pure, disc9_defEqList_ok]
QED

Theorem disc9_fueled_if_bind_ok[local]:
  CL_FueledM_ok p /\ CL_FueledM_ok k ==>
  CL_FueledM_ok (CL_FueledM_bind p (\b. if b then k else CL_FueledM_pure e))
Proof
  strip_tac >> irule CL_FueledM_ok_bind >> simp [] >> Cases >> simp [CL_FueledM_ok_pure]
QED

Theorem disc9_fueled_lift_ok[local]:
  CL_FueledM_ok (CL_liftFueled_FueledM what ob)
Proof
  Cases_on `ob` >> simp [CL_liftFueled_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem disc9_runs_if_bind[local]:
  !a. CL_Cached_Runs p a /\ CL_FueledM_ok p /\ CL_FueledM_ok k /\
  (if a then CL_Cached_Runs k b else e = b) ==>
  CL_Cached_Runs (CL_FueledM_bind p (\r. if r then k else CL_FueledM_pure e)) b
Proof
  gen_tac >> strip_tac >> match_mp_tac disc9_runs_bind_mono >> qexists_tac `a` >>
  Cases_on `a` >> fs [CL_Cached_Runs_pure_eq, CL_FueledM_ok_pure]
QED

fun disc9_cert_witness (asl,w) =
  let val (x,t) = dest_exists w
      val p = find_term (fn q => is_comb q andalso aconv (rand q) x andalso
        is_comb (rator q) andalso same_const (rator (rator q)) ``CL_Cached_Runs``) t
      in case List.find (fn q => is_comb q andalso aconv (rator q) (rator p)) asl of
       SOME a => EXISTS_TAC (rand a) (asl,w)
     | NONE => NO_TAC (asl,w) end;

fun disc9_finish_cert g =
  (simp [CL_Cached_Runs_pure_eq] >>
   TRY (match_mp_tac disc9_runs_if_bind >> disc9_cert_witness >>
        simp [disc9_iotaCase3_ok, disc9_defEqList_ok, disc9_iotaCertsFull_ok,
              disc9_iotaIndex_ok, disc9_fueled_lift_ok, disc9_fueled_if_bind_ok, CL_FueledM_ok_pure] >>
        disc9_finish_cert)) g;

fun disc9_debug tag tac (g as (asl,w)) = tac g handle e =>
  (print ("FAILED STAGE " ^ tag ^ "\n");
   let val old = !Globals.max_print_depth
       val _ = Globals.max_print_depth := 17
       val _ = List.app (fn t => (print_term t; print "\n")) (List.rev asl)
       val _ = print "\nGOAL\n"
       val _ = print_term w
       val _ = Globals.max_print_depth := old
   in raise e end);

(* Lean: ConLeche.Cached.iotaCertC_spec  Verify_Cached_DiscC3.lean:1150 *)
Theorem CL_Cached_iotaCertC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (us:CL_Level list) (args:CL_Expr list) (k:num).
          CL_Cached_AllWS d (TAKE k args) ==>
          (!(cj:CL_Name) (cjn:CL_Name) (usj:CL_Level list) (cvj:CL_ConstantVal).
             CL_Cached_ctorValQ env cjn = SOME cvj ==>
             (!(induct:CL_Name) (cnP:num) (rl:CL_RecRule).
                CL_Cached_OptRuleOK (SOME rl) ==>
                (!(margs:CL_Expr list).
                   CL_Cached_AllWS d margs ==>
                   CL_Triple_CheckCM
                     (CL_Cached_iotaCertI mode (CL_mkFEnv env) eager f d cv mI rP isK us args k cj cjn usj
                        cvj
                        induct
                        cnP
                        rl
                        margs)
                     (\(s:CL_Cached_CState). s = s0)
                     (\(b:bool) (s':CL_Cached_CState).
                        CL_Cached_CSOK mode eager env s' /\
                        CL_Cached_Runs
                          (CL_Cached_iotaCertP_FueledM (CL_fueledFns mode eager env) env d cv mI rP isK us
                             (TAKE k args)
                             usj
                             cvj
                             induct
                             cnP
                             rl
                             margs)
                          b))))))
Proof
  rw [CL_Triple_CheckCM_run] >>
  disc9_debug "1" (drule_then strip_assume_tac CL_Cached_ctorValQ_some) >>
  `~CL_Expr_hasFvar cvj.type` by metis_tac [CL_Cached_EnvWF_ctorTy_closed] >>
  `CL_Expr_WScoped d (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type)` by
    metis_tac [CL_Cached_wscoped_instLevels] >>
  `CL_Cached_AllWS d (TAKE cnP margs) /\
   CL_Cached_AllWS d (DROP rP (TAKE mI (TAKE k args)))` by
    metis_tac [CL_Cached_AllWS_take, CL_Cached_AllWS_drop] >>
  gvs [CL_Cached_iotaCertI_def, CL_Cached_mkFEnv_find_fun,
       CL_Cached_iotaCertP_FueledM_def, CL_Cached_recFireComparands_eq,
       CL_iotaCaseAt_FueledM_def, CL_Cached_fireCmp_fst_length] >>
  disc9_debug "11" (Cases_on `CL_iotaNoCert (CL_Env_findQ env) isK induct (CL_recFireLevelCount rl cvj.levelParams)`) >>
  gvs [disc9_fueled_pure_bind, CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  disc9_debug "13" (Cases_on `rl.fire`) >>
  gvs [CL_Cached_OptRuleOK_def, CL_Cached_FireClosed_def,
       CL_Cached_fireCmp_plain, CL_Cached_fireCmp_levels, CL_Cached_fireCmp_nested,
       CL_Cached_substLevelTreesM_def, CL_StateT_bind_pure] >>
  gvs [Once CL_StateT_bind_ok] >> disc9_debug "use-case3" (disc9_use (REWRITE_RULE [CL_Cached_mkFEnv_find_fun] CL_Cached_iotaCase3C_spec)) >>
  disc9_debug "18" (rename1 `CL_Cached_iotaCase3I _ _ _ _ _ _ _ _ _ = CL_Except_ok (c3,_)`) >>
  disc9_debug "19" (Cases_on `c3`) >> gvs [CL_StateT_pure_apply] >>
  TRY (disc9_finish_cert >> NO_TAC) >>
  gvs [Once CL_StateT_bind_ok] >> disc9_debug "use-equiv" (disc9_use CL_Cached_isEquivListLM_spec) >>
  disc9_debug "22" (rename1 `CL_Cached_isEquivListLM _ _ _ = CL_Except_ok (ob,_)`) >>
  disc9_debug "23" (Cases_on `ob`) >>
  gvs [CL_liftFueled_def, CL_liftFueled_FueledM_def, CL_StateT_bind_throw,
       CL_StateT_throw_apply, CL_StateT_bind_pure, disc9_fueled_pure_bind] >>
  disc9_debug "26" (Cases_on `x:bool`) >> gvs [CL_StateT_pure_apply] >>
  ASM_REWRITE_TAC [CL_liftFueled_FueledM_def, disc9_fueled_pure_bind] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> REWRITE_TAC [COND_CLAUSES] >>
  TRY (disc9_finish_cert >> NO_TAC) >>
  TRY (gvs [Once CL_StateT_bind_ok] >> disc9_use CL_Cached_pinArgsC_spec >> gvs []) >>
  `CL_Cached_AllWS d (SND (CL_Cached_fireCmp rl.fire cnP cv.levelParams us cvj.levelParams (TAKE k args) rP))` by
    (gvs [CL_Cached_fireCmp_plain, CL_Cached_fireCmp_nested, CL_Cached_fireCmp_levels] >>
     metis_tac [CL_Cached_AllWS_take, CL_Cached_allWS_pinInst]) >>
  gvs [CL_Cached_fireCmp_plain, CL_Cached_fireCmp_nested, CL_Cached_fireCmp_levels,
       Once CL_StateT_bind_ok] >>
  disc9_debug "34" (disc9_use CL_Cached_defEqListC_spec) >>
  disc9_debug "35" (rename1 `CL_Cached_defEqListI _ _ _ _ _ _ _ _ = CL_Except_ok (c2,_)`) >>
  disc9_debug "36" (Cases_on `c2`) >> gvs [CL_StateT_pure_apply] >>
  TRY (disc9_finish_cert >> NO_TAC) >>
  gvs [Once CL_StateT_bind_ok] >>
  disc9_debug "39" (`IS_SOME (CL_Env_findQ env cjn)` by simp []) >> disc9_debug "use-const" (disc9_use CL_Cached_constTyAtM_spec) >>
  gvs [CL_Cached_constTyOf_def, CL_ConstantInfo_toConstantVal_def, Once CL_StateT_bind_ok] >>
  disc9_debug "41" (disc9_use CL_Cached_iotaCertsFullC_spec) >>
  disc9_debug "42" (rename1 `CL_Cached_iotaCertsFullI _ _ _ _ _ _ _ _ = CL_Except_ok (c1,_)`) >>
  disc9_debug "43" (Cases_on `c1`) >> gvs [CL_StateT_pure_apply] >>
  TRY (disc9_finish_cert >> NO_TAC) >>
  disc9_debug "45" (disc9_use CL_Cached_iotaIndexOkC_spec) >> gvs [] >> disc9_finish_cert
QED

fun disc9_mono ths =
  rpt (FIRST [simp (CL_FueledM_ok_pure :: disc9_fueled_fns_ok :: ths) >> NO_TAC,
              irule CL_FueledM_ok_bind, conj_tac, gen_tac,
              CHANGED_TAC (CONV_TAC (DEPTH_CONV BETA_CONV)),
              (fn g as (_,w) => if is_comb w andalso is_cond (rand w)
                                then IF_CASES_TAC g else BasicProvers.TOP_CASE_TAC g)]);

Theorem disc9_familyNeverZero_ok[local]:
  CL_FueledM_ok (CL_familyNeverZeroAt_FueledM (CL_fueledFns mode eager env).whnf cvT caps us)
Proof
  simp [CL_familyNeverZeroAt_FueledM_def, CL_formerNeverZeroAt_FueledM_def] >>
  disc9_mono [disc9_formerSortLoop_ok]
QED

Theorem disc9_proofIrrel_ok[local]:
  CL_FueledM_ok (CL_proofIrrel_FueledM (CL_fueledFns mode eager env) d a b)
Proof
  simp [CL_proofIrrel_FueledM_def] >> disc9_mono [disc9_fueled_lift_ok]
QED

Theorem disc9_majorToCtor_ok[local]:
  CL_FueledM_ok (CL_majorToCtor_FueledM mode (CL_fueledFns mode eager env) env d c isK rules major)
Proof
  simp [CL_majorToCtor_FueledM_def] >> disc9_mono [disc9_familyNeverZero_ok, disc9_proofIrrel_ok]
QED

Theorem disc9_litMajorToCtor_ok[local]:
  CL_FueledM_ok (CL_litMajorToCtor_FueledM (CL_fueledFns mode eager env) env d major)
Proof
  Cases_on `major` >> simp [CL_litMajorToCtor_FueledM_def, CL_FueledM_ok_pure] >>
  TRY (rename1 `CL_Expr_lit lit` >> Cases_on `lit` >>
       simp [CL_litMajorToCtor_FueledM_def, CL_FueledM_ok_pure] >> disc9_mono [])
QED

Theorem disc9_prepareMajor_ok[local]:
  CL_FueledM_ok (CL_prepareMajor_FueledM mode (CL_fueledFns mode eager env) env d c isK rules major)
Proof
  simp [CL_prepareMajor_FueledM_def, disc9_fueled_pure_bind] >>
  disc9_mono [disc9_majorToCtor_ok, disc9_litMajorToCtor_ok]
QED

Theorem disc9_iotaCertP_ok[local]:
  CL_FueledM_ok (CL_Cached_iotaCertP_FueledM (CL_fueledFns mode eager env) env d cv mI rP isK
                 us args usj cvj induct cnP rl margs)
Proof
  simp [CL_Cached_iotaCertP_FueledM_def, CL_iotaCaseAt_FueledM_def] >>
  disc9_mono [disc9_iotaCase3_ok, disc9_fueled_lift_ok, disc9_defEqList_ok,
              disc9_iotaCertsFull_ok, disc9_iotaIndex_ok]
QED

fun disc9_finish_rec g =
  (simp [] >> match_mp_tac disc9_runs_bind_mono >> disc9_cert_witness >>
   simp [disc9_prepareMajor_ok, CL_Cached_iotaRecK_stuck_FueledM,
         CL_Cached_iotaRecK_FueledM_def,
         CL_Cached_iotaCertGate_of_FueledM, disc9_fueled_fns_ok,
         disc9_pointfree_last CL_Cached_iotaRecFire_FueledM_def,
         CL_Cached_Runs_pure_eq, CL_FueledM_ok_pure] >>
   TRY (conj_tac >- disc9_mono [disc9_iotaCertP_ok]) >>
   match_mp_tac disc9_runs_if_bind >> disc9_cert_witness >>
   simp [disc9_iotaCertP_ok, CL_FueledM_ok_pure, CL_Cached_Runs_pure_eq]) g;

(* Lean: ConLeche.Cached.iotaRecC_spec  Verify_Cached_DiscC3.lean:1172 *)
Theorem CL_Cached_iotaRecC_spec:
  !(eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC CL_CheckMode_verified eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (c:CL_Name) (us:CL_Level list) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list) (args:CL_Expr list) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified eager env s0 ==>
       CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
       LENGTH us = LENGTH cv.levelParams ==>
       mI + 1 <= LENGTH args ==>
       CL_Cached_AllWS d args ==>
       CL_Triple_CheckCM
         (CL_Cached_iotaRecI CL_CheckMode_verified (CL_mkFEnv env) eager f d c us cv mI rP isK rules args)
         (\(s:CL_Cached_CState). s = s0)
         (\(oo:CL_Expr option) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified eager env s' /\
            CL_Cached_Runs
              (CL_iotaRec_FueledM CL_CheckMode_verified (CL_fueledFns CL_CheckMode_verified eager env) env d
                 (CL_Expr_mkAppN (CL_Expr_const c us) (TAKE (mI + 1) args)))
              oo /\
            CL_Cached_OptWS d oo))
Proof
  rw [CL_Triple_CheckCM_run] >>
  `CL_Expr_WScoped d (CL_Cached_spineArg args mI)` by metis_tac [CL_Cached_AllWS_spineArg] >>
  `CL_Cached_AllWS d (TAKE (mI + 1) args)` by metis_tac [CL_Cached_AllWS_take] >>
  `CL_Cached_AllRulesOK rules` by metis_tac [CL_Cached_EnvWF_rules_ok] >>
  gvs [CL_Cached_iotaRecI_eq, CL_FEnv_ok_mkFEnv, CL_Cached_iotaRec_eq_FueledM,
       disc9_fueled_fns_ok, CL_Expr_getAppFn_mkAppN, CL_Expr_getAppArgs_mkAppN,
       CL_Expr_getAppFn_def, CL_Expr_getAppArgs_def, CL_Cached_length_take_of_le,
       CL_Cached_take_getD_of_lt, CL_Cached_OptWS_def] >>
  disc9_debug "rec: Cases_on IS_SOME (C" (Cases_on `IS_SOME (CL_Expr_peelPis (mI + 1) cv.type)`) >>
  gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq, CL_Cached_OptWS_def] >>
  gvs [Once CL_StateT_bind_ok] >> disc9_use CL_Cached_prepareMajorC_spec >>
  disc9_debug "rec: rename1 CL_Cached_p" (rename1 `CL_Cached_prepareMajorI _ _ _ _ _ _ _ _ _ _ = CL_Except_ok (view,_)`) >>
  disc9_debug "rec: Cases_on view" (Cases_on `view`) >>
  gvs [CL_Cached_MajorView_expr_def, CL_Cached_MajorView_OK_ctor, CL_Cached_MajorView_OK_stuck,
       CL_Cached_getAppArgsArr_toList, CL_StateT_bind_pure, CL_StateT_pure_apply, CL_Cached_OptWS_def] >>
  TRY (disc9_finish_rec >> NO_TAC) >>
  disc9_debug "rec: rename1 CL_Env_find" (rename1 `CL_Env_findQ env cj = SOME (CL_ConstantInfo_ctorInfo cvj cnP nF induct)`) >>
  disc9_debug "rec: rename1 CL_Expr_get" (rename1 `CL_Expr_getAppFn major = CL_Expr_const cj usj`) >>
  disc9_debug "rec: Cases_on CL_Cached_" (Cases_on `CL_Cached_findRule rules cj`) >> gvs [CL_StateT_pure_apply, CL_Cached_OptWS_def, CL_StateT_bind_pure,
                                                CL_Cached_getAppArgsArr_toList] >>
  TRY (disc9_finish_rec >> NO_TAC) >>
  disc9_debug "rec: rename1 CL_Cached_f" (rename1 `CL_Cached_findRule rules cj = SOME rl`) >>
  disc9_debug "rec: Cases_on LENGTH (CL" (Cases_on `LENGTH (CL_Expr_getAppArgs major) = cnP + rl.nfields`) >>
  gvs [CL_Cached_certAtI_def, CL_CheckMode_verifiedChecks_def, CL_StateT_pure_apply, CL_Cached_OptWS_def] >>
  TRY (disc9_finish_rec >> NO_TAC) >>
  `CL_Cached_ctorValQ env cj = SOME cvj` by metis_tac [CL_Cached_ctorValQ_of] >>
  `CL_Cached_OptRuleOK (SOME rl)` by metis_tac [CL_Cached_allRulesOK_find] >>
  `CL_Cached_AllWS d (CL_Expr_getAppArgs major)` by metis_tac [CL_Cached_allWS_getAppArgs] >>
  gvs [Once CL_StateT_bind_ok] >> disc9_use CL_Cached_iotaCertC_spec >>
  disc9_debug "rec: rename1 CL_Cached_i" (rename1 `CL_Cached_iotaCertI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = CL_Except_ok (cert,_)`) >>
  disc9_debug "rec: Cases_on cert" (Cases_on `cert`) >> gvs [CL_StateT_pure_apply, CL_Cached_OptWS_def] >>
  TRY (disc9_finish_rec >> NO_TAC) >>
  `CL_Cached_ruleBodyOf env c cj us =
     SOME (CL_Expr_instantiateLevelParams cv.levelParams us (CL_Expr_lamBody (rP + rl.nfields) rl.rhs))` by
       metis_tac [CL_Cached_ruleBodyOf_some] >>
  gvs [Once CL_StateT_bind_ok, CL_StateT_pure_apply] >>
  `IS_SOME (CL_Cached_ruleBodyOf env c cj us)` by simp [] >>
  disc9_debug "rec: disc9_use CL_Cached_" (disc9_use CL_Cached_ruleBodyAtM_spec) >>
  gvs [CL_Cached_iotaReduct_eq, CL_Cached_OptWS_def, CL_Cached_OptRuleOK_def] >>
  `CL_Expr_WScoped d (CL_RecRule_iotaReduct rl cv.levelParams us rP
     (TAKE rP (TAKE (mI + 1) args) ++ DROP cnP (CL_Expr_getAppArgs major)))` by
       metis_tac [CL_Cached_AllWS_take, CL_Cached_AllWS_drop, CL_Cached_AllWS_append,
                  CL_Cached_wscoped_iotaReduct] >>
  disc9_finish_rec
QED
