Theory CL3_Verify_PairM_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3InstancesPairM CL_T3PairM CL_T3FEnvOk CL_T3TeleS
  CL_T3Triple CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT3_Kernel_CoreDefs CLT_Kernel_Level CLT_Kernel_PropWhen
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_PairM_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem pairm_defeqDomain_snd[local]:
  !r1 r2 d fvs ty1 ty2 dom2.
    SND (CL_defeqDomain_PairM (CL_pairFns_PairM r1 r2) d fvs ty1 ty2 dom2) =
      CL_defeqDomain_CheckM r2 d fvs ty1 ty2 dom2
Proof
  simp [CL_defeqDomain_PairM_def, CL_defeqDomain_CheckM_def,
        CL_pairFns_PairM_def, CL_PairM_pure_def, COND_RAND]
QED

Theorem pairm_defeqBindersInner_snd[local]:
  !mode r1 r2 lam d b1 b2.
    SND (CL_defeqBindersInner_PairM mode (CL_pairFns_PairM r1 r2) lam d b1 b2) =
      CL_defeqBindersInner_CheckM mode r2 lam d b1 b2
Proof
  simp [CL_defeqBindersInner_PairM_def, CL_defeqBindersInner_CheckM_def,
        CL_pairFns_PairM_def, CL_PairM_bind_def, CL_PairM_pure_def, COND_RAND]
QED

(* Lean: ConLeche.defeqBinders_snd  Verify_PairM.lean:280 *)
Theorem CL_defeqBinders_snd_PairM:
  !(mode:CL_CheckMode) (r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(lam:bool) (fuel:num) (d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (body1:CL_Expr) (ty2:CL_Expr) (body2:CL_Expr).
       SND (CL_defeqBinders_PairM mode (CL_pairFns_PairM r1 r2) lam fuel d fvs ty1 body1 ty2 body2) =
         CL_defeqBinders_CheckM mode r2 lam fuel d fvs ty1 body1 ty2 body2)
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> Induct_on `fuel` >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_defeqBinders_PairM_def, CL_defeqBinders_CheckM_def] >>
  simp [CL_PairM_bind_def, CL_PairM_pure_def, COND_RAND,
        pairm_defeqDomain_snd, pairm_defeqBindersInner_snd] >>
  rpt (CASE_TAC >> simp [pairm_defeqBindersInner_snd])
QED

Theorem pairm_defEqList_projections[local]:
  !r1 r2 env d xs ys.
    FST (CL_defEqList_PairM (CL_pairFns_PairM r1 r2) env d xs ys) =
      CL_defEqList_CheckM r1 env d xs ys /\
    SND (CL_defEqList_PairM (CL_pairFns_PairM r1 r2) env d xs ys) =
      CL_defEqList_CheckM r2 env d xs ys
Proof
  rpt gen_tac >> qid_spec_tac `ys` >> Induct_on `xs` >>
  Cases_on `ys` >>
  simp [CL_defEqList_PairM_def, CL_defEqList_CheckM_def, CL_pairFns_PairM_def,
        CL_PairM_pure_def, CL_PairM_bind_def, COND_RAND]
QED

(* Lean: ConLeche.iotaIndexOk_fst  Verify_PairM.lean:297 *)
Theorem CL_iotaIndexOk_fst_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (mI:num) (rP:num) (cnP:num) (tyCtor:CL_Expr) (margs:CL_Expr list) (idx:CL_Expr list).
       FST (CL_iotaIndexOk_PairM (CL_pairFns_PairM r1 r2) env d mI rP cnP tyCtor margs idx) =
         CL_iotaIndexOk_CheckM r1 env d mI rP cnP tyCtor margs idx)
Proof
  rpt strip_tac >> Cases_on `mI = rP` >> Cases_on `CL_piResidual tyCtor margs` >>
  simp [CL_iotaIndexOk_PairM_def, CL_iotaIndexOk_CheckM_def,
        CL_PairM_pure_def, pairm_defEqList_projections]
QED

(* Lean: ConLeche.iotaIndexOk_snd  Verify_PairM.lean:308 *)
Theorem CL_iotaIndexOk_snd_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (mI:num) (rP:num) (cnP:num) (tyCtor:CL_Expr) (margs:CL_Expr list) (idx:CL_Expr list).
       SND (CL_iotaIndexOk_PairM (CL_pairFns_PairM r1 r2) env d mI rP cnP tyCtor margs idx) =
         CL_iotaIndexOk_CheckM r2 env d mI rP cnP tyCtor margs idx)
Proof
  rpt strip_tac >> Cases_on `mI = rP` >> Cases_on `CL_piResidual tyCtor margs` >>
  simp [CL_iotaIndexOk_PairM_def, CL_iotaIndexOk_CheckM_def,
        CL_PairM_pure_def, pairm_defEqList_projections]
QED

(* Lean: ConLeche.defeqArg_fst  Verify_PairM.lean:319 *)
Theorem CL_defeqArg_fst_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(d:num) (a:CL_Expr) (ta:CL_Expr) (ty:CL_Expr).
       FST (CL_defeqArg_PairM (CL_pairFns_PairM r1 r2) d a ta ty) = CL_defeqArg_CheckM r1 d a ta ty)
Proof
  rpt strip_tac >> simp [CL_defeqArg_PairM_def, CL_defeqArg_CheckM_def,
                         COND_RAND, CL_pairFns_PairM_def]
QED

(* Lean: ConLeche.defeqArg_snd  Verify_PairM.lean:323 *)
Theorem CL_defeqArg_snd_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(d:num) (a:CL_Expr) (ta:CL_Expr) (ty:CL_Expr).
       SND (CL_defeqArg_PairM (CL_pairFns_PairM r1 r2) d a ta ty) = CL_defeqArg_CheckM r2 d a ta ty)
Proof
  rpt strip_tac >> simp [CL_defeqArg_PairM_def, CL_defeqArg_CheckM_def,
                         COND_RAND, CL_pairFns_PairM_def]
QED

(* Lean: ConLeche.defeqSpine_fst  Verify_PairM.lean:327 *)
Theorem CL_defeqSpine_fst_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       FST (CL_defeqSpine_PairM (CL_pairFns_PairM r1 r2) env d a b) = CL_defeqSpine_CheckM r1 env d a b)
Proof
  rpt strip_tac >> Cases_on `CL_Expr_getAppFn a` >>
  simp [CL_defeqSpine_PairM_def, CL_defeqSpine_CheckM_def, CL_PairM_pure_def] >>
  Cases_on `CL_Expr_getAppFn b` >>
  simp [CL_PairM_pure_def, COND_RAND] >>
  rpt (CASE_TAC >> simp [CL_PairM_pure_def, pairm_defEqList_projections])
QED

(* Lean: ConLeche.defeqSpine_snd  Verify_PairM.lean:338 *)
Theorem CL_defeqSpine_snd_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr).
       SND (CL_defeqSpine_PairM (CL_pairFns_PairM r1 r2) env d a b) = CL_defeqSpine_CheckM r2 env d a b)
Proof
  rpt strip_tac >> Cases_on `CL_Expr_getAppFn a` >>
  simp [CL_defeqSpine_PairM_def, CL_defeqSpine_CheckM_def, CL_PairM_pure_def] >>
  Cases_on `CL_Expr_getAppFn b` >>
  simp [CL_PairM_pure_def, COND_RAND] >>
  rpt (CASE_TAC >> simp [CL_PairM_pure_def, pairm_defEqList_projections])
QED

(* Lean: ConLeche.liftFueled_fst_proj  Verify_PairM.lean:349 *)
Theorem CL_liftFueled_fst_proj_PairM:
  !(what:CL_String) (oo:'alpha option). FST (CL_liftFueled_PairM what oo) = CL_liftFueled_CheckM what oo
Proof
  rpt gen_tac >> Cases_on `oo` >>
  simp [CL_liftFueled_PairM_def, CL_liftFueled_CheckM_def,
        CL_PairM_pure_def, CL_PairM_throw_def]
QED

(* Lean: ConLeche.liftFueled_snd_proj  Verify_PairM.lean:353 *)
Theorem CL_liftFueled_snd_proj_PairM:
  !(what:CL_String) (oo:'alpha option). SND (CL_liftFueled_PairM what oo) = CL_liftFueled_CheckM what oo
Proof
  rpt gen_tac >> Cases_on `oo` >>
  simp [CL_liftFueled_PairM_def, CL_liftFueled_CheckM_def,
        CL_PairM_pure_def, CL_PairM_throw_def]
QED

(* Lean: ConLeche.formerSortLoop_fst  Verify_PairM.lean:357 *)
Theorem CL_formerSortLoop_fst_PairM:
  !(wh:num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except # (CL_CheckError, CL_Expr) CL_Except).
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (wh a0 a1)) ==>
    (!(wh':num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except).
       (!(d:num) (e:CL_Expr). FST (wh d e) = wh' d e) ==>
       (!(d:num) (n:num) (e:CL_Expr).
          FST (CL_formerSortLoop_PairM wh d n e) = CL_formerSortLoop_CheckM wh' d n e))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  Induct_on `n` >> rpt gen_tac >>
  simp [CL_formerSortLoop_PairM_def, CL_formerSortLoop_CheckM_def,
        CL_PairM_bind_def] >>
  AP_TERM_TAC >> REWRITE_TAC [FUN_EQ_THM] >> Cases >>
  simp [CL_PairM_pure_def]
QED

(* Lean: ConLeche.formerNeverZeroAt_fst_proj  Verify_PairM.lean:373 *)
Theorem CL_formerNeverZeroAt_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(cvT:CL_ConstantVal) (caps:CL_IndCaps) (us:CL_Level list).
       FST (CL_formerNeverZeroAt_PairM (CL_pairFns_PairM r1 r2).whnf cvT caps us) =
         CL_formerNeverZeroAt_CheckM r1.whnf cvT caps us)
Proof
  rpt strip_tac >>
  `!d n e. FST (CL_formerSortLoop_PairM (CL_pairFns_PairM r1 r2).whnf d n e) =
           CL_formerSortLoop_CheckM r1.whnf d n e` by
    (irule CL_formerSortLoop_fst_PairM >>
     fs [CL_FnsRel_PairM_def, CL_pairFns_PairM_def]) >>
  Cases_on `CL_formerResSort cvT.type` >>
  simp [CL_formerNeverZeroAt_PairM_def, CL_formerNeverZeroAt_CheckM_def,
        CL_PairM_bind_def, CL_PairM_pure_def] >>
  AP_TERM_TAC >> REWRITE_TAC [FUN_EQ_THM] >> Cases >> simp [CL_PairM_pure_def]
QED

(* Lean: ConLeche.iotaCase3At_fst_proj  Verify_PairM.lean:383 *)
Theorem CL_iotaCase3At_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(findQ:CL_Name -> CL_ConstantInfo option) (isK:bool) (induct:CL_Name) (us:CL_Level list).
       FST (CL_iotaCase3At_PairM (CL_pairFns_PairM r1 r2).whnf findQ isK induct us) =
         CL_iotaCase3At_CheckM r1.whnf findQ isK induct us)
Proof
  rpt strip_tac >> Cases_on `isK` >>
  simp [CL_iotaCase3At_PairM_def, CL_iotaCase3At_CheckM_def, CL_PairM_pure_def] >>
  rpt (CASE_TAC >> simp [CL_PairM_bind_def, CL_PairM_pure_def,
                         CL_formerNeverZeroAt_fst_proj_PairM, COND_RAND])
QED

(* Lean: ConLeche.familyNeverZeroAt_fst_proj  Verify_PairM.lean:397 *)
Theorem CL_familyNeverZeroAt_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(cvT:CL_ConstantVal) (caps:CL_IndCaps) (us:CL_Level list).
       FST (CL_familyNeverZeroAt_PairM (CL_pairFns_PairM r1 r2).whnf cvT caps us) =
         CL_familyNeverZeroAt_CheckM r1.whnf cvT caps us)
Proof
  rpt strip_tac >>
  simp [CL_familyNeverZeroAt_PairM_def, CL_familyNeverZeroAt_CheckM_def,
        CL_PairM_pure_def, COND_RAND, CL_formerNeverZeroAt_fst_proj_PairM]
QED

(* Lean: ConLeche.iotaCaseAt_fst_proj  Verify_PairM.lean:405 *)
Theorem CL_iotaCaseAt_fst_proj_PairM:
  !(r1:CL_CoreFns_CheckM) (r2:CL_CoreFns_CheckM).
    CL_FnsRel_PairM r1 r2 ==>
    (!(findQ:CL_Name -> CL_ConstantInfo option) (isK:bool) (induct:CL_Name) (us:CL_Level list).
       FST (CL_iotaCaseAt_PairM (CL_pairFns_PairM r1 r2).whnf findQ isK induct us) =
         CL_iotaCaseAt_CheckM r1.whnf findQ isK induct us)
Proof
  rpt strip_tac >>
  simp [CL_iotaCaseAt_PairM_def, CL_iotaCaseAt_CheckM_def,
        CL_PairM_pure_def, COND_RAND, CL_iotaCase3At_fst_proj_PairM]
QED
