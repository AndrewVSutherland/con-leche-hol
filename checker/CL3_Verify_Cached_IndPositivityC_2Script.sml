Theory CL3_Verify_Cached_IndPositivityC_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CheckerC CLT3_Cached_ExprOpsC
  CLT3_Cached_IndPositivity CLT3_Cached_StateC CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_FEnv
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CLT_Kernel_ExprOps CLT3_Kernel_Level CLT3_Cached_CoreC CLT_Kernel_Level
  CLT3_Kernel_Core CLT3_Kernel_CheckerBase CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_ExprOps
  CLT_Kernel_Basis_Names CLT3_Kernel_Name CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_SumInstall_1 CL3_Verify_Cached_IndWalksC_1
  CL3_Verify_Cached_IndWalksC_2 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3
  CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7
  CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11
  CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15
  CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19
  CL3_Verify_Cached_OpsC_20 CL3_Verify_Cached_IndPositivityC_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.structUsedLaterC_eq  Verify_Cached_IndPositivityC.lean:127 *)
Theorem CL_Cached_structUsedLaterC_eq:
  !(cty:CL_Expr) (nP:num) (j:num). CL_Cached_structUsedLaterC cty nP j <=> CL_structUsedLater cty nP j
Proof
  simp [CL_Cached_structUsedLaterC_def, CL_structUsedLater_def,
        CL_Cached_hasLooseBVarBC_spec]
QED

(* Lean: ConLeche.Cached.nestCtorsC_eq  Verify_Cached_IndPositivityC.lean:131 *)
Theorem CL_Cached_nestCtorsC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ctx:CL_NestCtx) (fuelOf:CL_Expr -> num) (rec:num -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) (prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (names:CL_Name list) (holes:CL_Expr list) (cs:(CL_ConstantVal # num) list) (st:CL_NestState).
       CL_Cached_nestCtorsC mode ctx fe fuelOf rec prog hi us ds names holes cs st =
         CL_nestCtors_CheckCM ctx (CL_Cached_sharedOpsC mode fe) fe.env
           (\(crest:CL_Expr). rec (fuelOf crest))
           prog
           hi
           us
           ds
           names
           holes
           cs
           st)
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  qid_spec_tac `st` >> Induct_on `cs` >-
    simp [CL_Cached_nestCtorsC_def, CL_nestCtors_CheckCM_def] >>
  rpt gen_tac >> rename1 `CL_Cached_nestCtorsC _ _ _ _ _ _ _ _ _ _ _ (cvp :: cs) _ = _` >> PairCases_on `cvp` >>
  simp [Once CL_Cached_nestCtorsC_def, Once CL_nestCtors_CheckCM_def,
        CL_Cached_nestCrestC_eq, CL_Expr_instLevelParams_spec,
        CL_Cached_nestFieldsC_eq, CL_Expr_closeTelescopeC_eq,
        CL_Cached_structUsedLaterC_eq, CL_Expr_getAppArgsC_spec, CL_Expr_nestOccC_spec,
        CL_Cached_nestCtorNfC_def, CL_nestCtorNf_def, CL_Cached_nestHoleImgC_eq,
        CL_Expr_replaceFVarsC_spec, CL_Cached_replaceFVarsC_fun,
        CL_Cached_sharedOpsC_def, CL_Cached_opI_def, CL_Cached_opS_def]
QED

(* Lean: ConLeche.Cached.nestGrowGroupC_eq  Verify_Cached_IndPositivityC.lean:147 *)
Theorem CL_Cached_nestGrowGroupC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ctx:CL_NestCtx) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (cs:CL_Name list) (grp:(CL_Name # CL_Expr) list).
       CL_Cached_nestGrowGroupC mode ctx fe hi us ds cs grp =
         CL_nestGrowGroup_CheckCM ctx (CL_Cached_sharedOpsC mode fe) fe.env hi us ds cs grp)
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  qid_spec_tac `grp` >> Induct_on `cs` >>
  simp [Once CL_Cached_nestGrowGroupC_def, Once CL_nestGrowGroup_CheckCM_def,
        CL_Cached_nestInstTypeC_eq]
QED

(* Lean: ConLeche.Cached.nestFrameC_eq  Verify_Cached_IndPositivityC.lean:155 *)
Theorem CL_Cached_nestFrameC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ctx:CL_NestCtx) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) (prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (nPc:num) (grp:(CL_Name # CL_Expr) list) (st:CL_NestState).
       CL_Cached_nestFrameC mode ctx fe rec prog hi us ds nPc grp st =
         CL_nestFrame_CheckCM ctx (CL_Cached_sharedOpsC mode fe) fe.env rec prog hi us ds nPc grp st)
Proof
  rw [CL_Cached_nestFrameC_def, CL_nestFrame_CheckCM_def,
      CL_Cached_familyKeyChecksC_eq, CL_Cached_nestCtorsC_eq]
QED

(* Lean: ConLeche.Cached.nestContNewC_eq  Verify_Cached_IndPositivityC.lean:164 *)
Theorem CL_Cached_nestContNewC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ctx:CL_NestCtx) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) (prog:CL_NestHole list) (kb:num) (n:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (nPc:num) (cty:CL_Expr) (st:CL_NestState).
       CL_Cached_nestContNewC mode ctx fe rec prog kb n us ds nPc cty st =
         CL_nestContNew_CheckCM ctx (CL_Cached_sharedOpsC mode fe) fe.env rec prog kb n us ds nPc cty st)
Proof
  rw [CL_Cached_nestContNewC_def, CL_nestContNew_CheckCM_def,
      CL_Cached_nestGrowGroupC_eq, CL_Cached_nestFrameC_eq]
QED

(* Lean: ConLeche.Cached.nestContKeyC_eq  Verify_Cached_IndPositivityC.lean:173 *)
Theorem CL_Cached_nestContKeyC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ctx:CL_NestCtx) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) (prog:CL_NestHole list) (kb:num) (n:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (nPc:num) (cty:CL_Expr) (st:CL_NestState).
       CL_Cached_nestContKeyC mode ctx fe rec prog kb n us ds nPc cty st =
         CL_nestContKey_CheckCM ctx (CL_Cached_sharedOpsC mode fe) fe.env rec prog kb n us ds nPc cty st)
Proof
  rw [CL_Cached_nestContKeyC_def, CL_nestContKey_CheckCM_def,
      CL_Cached_nestContNewC_eq]
QED

(* Lean: ConLeche.Cached.nestContC_eq  Verify_Cached_IndPositivityC.lean:182 *)
Theorem CL_Cached_nestContC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ctx:CL_NestCtx) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) (prog:CL_NestHole list) (kb:num) (n:CL_Name) (us:CL_Level list) (args:CL_Expr list) (st:CL_NestState).
       CL_Cached_nestContC mode ctx fe rec prog kb n us args st =
         CL_nestCont_CheckCM ctx (CL_Cached_sharedOpsC mode fe) fe.env rec prog kb n us args st)
Proof
  rw [CL_Cached_nestContC_def, CL_nestCont_CheckCM_def,
      CL_Expr_nestOccC_spec, CL_Cached_nestInstTypeC_eq, CL_Cached_nestContKeyC_eq]
QED

(* Lean: ConLeche.Cached.nestPosC_eq  Verify_Cached_IndPositivityC.lean:191 *)
Theorem CL_Cached_nestPosC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ctx:CL_NestCtx) (fuel:num).
       CL_Cached_nestPosC mode fe ctx fuel =
         CL_nestPos_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env ctx fuel)
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> Induct_on `fuel` >> simp [FUN_EQ_THM] >>
  simp [Once CL_Cached_nestPosC_def, Once CL_nestPos_CheckCM_def,
        CL_Expr_nestOccC_spec, CL_Expr_instantiate1C_spec,
        CL_Expr_abstract1C_spec, CL_Expr_getAppArgsC_spec, CL_Cached_nestContC_eq,
        CL_Cached_sharedOpsC_def, CL_Cached_opW_def]
QED

(* Lean: ConLeche.Cached.nestHolesC_eq  Verify_Cached_IndPositivityC.lean:201 *)
Theorem CL_Cached_nestHolesC_eq:
  !(ctx:CL_NestCtx). CL_Cached_nestHolesC ctx = CL_nestHoles ctx
Proof
  simp [CL_Cached_nestHolesC_def, CL_nestHoles_def, CL_Expr_instPisWithC_eq]
QED

(* Lean: ConLeche.Cached.nestRootCanonC_eq  Verify_Cached_IndPositivityC.lean:204 *)
Theorem CL_Cached_nestRootCanonC_eq:
  !(ctx:CL_NestCtx) (cv:CL_ConstantVal). CL_Cached_nestRootCanonC ctx cv = CL_nestRootCanon ctx cv
Proof
  simp [CL_Cached_nestRootCanonC_def, CL_nestRootCanon_def,
        CL_Cached_nestCanonCrestC_eq, CL_Expr_instLevelParams_spec]
QED

(* Lean: ConLeche.Cached.piDomsOccC_eq  Verify_Cached_IndPositivityC.lean:208 *)
Theorem CL_Cached_piDomsOccC_eq:
  !(names:CL_Name list) (lo:num) (hi:num) (n:num) (e:CL_Expr).
    CL_Cached_piDomsOccC names lo hi n e <=> CL_Expr_piDomsOcc names lo hi n e
Proof
  rpt gen_tac >> qid_spec_tac `e` >> Induct_on `n` >> rpt gen_tac >> Cases_on `e` >>
  simp [CL_Cached_piDomsOccC_def, CL_Expr_piDomsOcc_def, CL_Expr_nestOccC_spec]
QED

(* Lean: ConLeche.Cached.nestUniformOkC_eq  Verify_Cached_IndPositivityC.lean:215 *)
Theorem CL_Cached_nestUniformOkC_eq:
  !(ctx:CL_NestCtx). CL_Cached_nestUniformOkC ctx = CL_nestUniformOk ctx
Proof
  simp [FUN_EQ_THM, CL_Cached_nestUniformOkC_def, CL_nestUniformOk_def,
        CL_Cached_piDomsOccC_eq, CL_Cached_nestRootCanonC_eq, CL_Expr_nestOccC_spec]
QED

(* Lean: ConLeche.Cached.nestUniformC_eq  Verify_Cached_IndPositivityC.lean:220 *)
Theorem CL_Cached_nestUniformC_eq:
  !(ctx:CL_NestCtx) (ctorss:(CL_ConstantVal # num) list list).
    CL_Cached_nestUniformC ctx ctorss = CL_nestUniform_CheckCM ctx ctorss
Proof
  simp [CL_Cached_nestUniformC_def, CL_nestUniform_CheckCM_def,
        CL_Cached_nestUniformOkC_eq]
QED

(* Lean: ConLeche.Cached.whnfWalkFuelC_eq  Verify_Cached_IndPositivityC.lean:224 *)
Theorem CL_Cached_whnfWalkFuelC_eq:
  CL_Cached_whnfWalkFuelC = CL_whnfWalkFuel
Proof
  simp [FUN_EQ_THM, CL_Cached_whnfWalkFuelC_def, CL_whnfWalkFuel_def, CL_Expr_depthC_spec]
QED
