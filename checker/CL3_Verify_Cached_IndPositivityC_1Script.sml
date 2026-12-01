Theory CL3_Verify_Cached_IndPositivityC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Expr CLT_Kernel_Name CLT3_Cached_IndPositivity
  CLT3_Cached_ExprNodes CLT3_Cached_ExprOpsC CLT3_Cached_CoreC CLT3_Kernel_Error CLT_Kernel_ExprOps
  CLT3_Kernel_Env CLT3_Kernel_FEnv CLT3_Cached_CheckerC CLT3_Kernel_Core CLT3_Kernel_CheckerBase
  CLT3_Cached_StateC CLT_Kernel_Env CLT_Kernel_Level CLT3_Kernel_Inductives_FieldTele
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Cached_IndWalksC_1 CL3_Verify_Cached_IndWalksC_2
  CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4
  CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8
  CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12
  CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16
  CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20
  CL3_Verify_Cached_WalkersC_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.appHoleAt?_eq  Verify_Cached_IndPositivityC.lean:33 *)
Theorem CL_Expr_appHoleAtQ_eq:
  !(f:CL_Name -> CL_Level list -> CL_Expr option) (b:num) (n:num) (a:CL_Expr) (x:CL_Expr).
    CL_Expr_appHoleAtQ f b n a x = CL_Expr_appHoleQ f b n (CL_Expr_app a x)
Proof
  rpt gen_tac >> Cases_on `n` >> Cases_on `x` >>
  simp [CL_Expr_appHoleAtQ_def, CL_Expr_appHoleQ_def, CL_Expr_phAppQ_def] >>
  IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.Expr.constHoleAt?_eq  Verify_Cached_IndPositivityC.lean:39 *)
Theorem CL_Expr_constHoleAtQ_eq:
  !(f:CL_Name -> CL_Level list -> CL_Expr option) (b:num) (n:num) (c:CL_Name) (us:CL_Level list).
    CL_Expr_constHoleAtQ f n c us = CL_Expr_appHoleQ f b n (CL_Expr_const c us)
Proof
  rpt gen_tac >> Cases_on `n` >>
  simp [CL_Expr_constHoleAtQ_def, CL_Expr_appHoleQ_def, CL_Expr_phAppQ_def]
QED

(* Lean: ConLeche.Expr.replaceAppsP_spec  Verify_Cached_IndPositivityC.lean:44 *)
Theorem CL_Expr_replaceAppsP_spec:
  !(f:CL_Name -> CL_Level list -> CL_Expr option) (b:num) (n:num) (e:CL_Expr).
    CL_Expr_replaceAppsP f b n e = CL_Expr_replaceApps f b n e
Proof
  rpt gen_tac >> Induct_on `e` >>
  simp [CL_Expr_replaceAppsP_def, CL_Expr_replaceApps_def,
        CL_Expr_appHoleAtQ_eq, GSYM CL_Expr_constHoleAtQ_eq,
        CL_Expr_mkApp_def, CL_Expr_mkLam_def, CL_Expr_mkForallE_def,
        CL_Expr_mkLetE_def, CL_Expr_mkProj_def]
QED

(* Lean: ConLeche.Expr.replaceAppsC_spec  Verify_Cached_IndPositivityC.lean:51 *)
Theorem CL_Expr_replaceAppsC_spec:
  !(f:CL_Name -> CL_Level list -> CL_Expr option) (b:num) (n:num) (e:CL_Expr).
    CL_Expr_replaceAppsC f b n e = CL_Expr_replaceApps f b n e
Proof
  simp [CL_Expr_replaceAppsC_def, CL_Expr_replaceAppsP_spec]
QED

(* Lean: ConLeche.Cached.replaceFVarsC_fun  Verify_Cached_IndPositivityC.lean:62 *)
Theorem CL_Cached_replaceFVarsC_fun:
  !(f:num -> CL_Expr option). CL_Expr_replaceFVarsC f = (\(e:CL_Expr). CL_Expr_replaceFVars f e)
Proof
  simp [FUN_EQ_THM, CL_Expr_replaceFVarsC_spec]
QED

(* Lean: ConLeche.Cached.replaceAppsC_fun  Verify_Cached_IndPositivityC.lean:67 *)
Theorem CL_Cached_replaceAppsC_fun:
  !(f:CL_Name -> CL_Level list -> CL_Expr option) (b:num) (n:num).
    CL_Expr_replaceAppsC f b n = (\(e:CL_Expr). CL_Expr_replaceApps f b n e)
Proof
  simp [FUN_EQ_THM, CL_Expr_replaceAppsC_spec]
QED

(* Lean: ConLeche.Cached.checkSpineAtC_eq  Verify_Cached_IndPositivityC.lean:74 *)
Theorem CL_Cached_checkSpineAtC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(d:num) (t:CL_Expr) (ass:CL_Expr list).
       CL_Cached_checkSpineAtC mode fe d t ass =
         CL_checkSpineAt_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env d t ass)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  Induct_on `ass` >> rpt gen_tac >> Cases_on `t` >>
  simp [CL_Cached_checkSpineAtC_def, CL_checkSpineAt_CheckCM_def,
        CL_Expr_instantiate1C_spec, CL_Cached_sharedOpsC_def,
        CL_Cached_opI_def, CL_Cached_opB_def, LET_THM]
QED

(* Lean: ConLeche.Cached.familyKeyCheckC_eq  Verify_Cached_IndPositivityC.lean:81 *)
Theorem CL_Cached_familyKeyCheckC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(findQ:CL_Name -> CL_ConstantInfo option) (d:num) (c:CL_Name) (us:CL_Level list) (ds:CL_Expr list).
       CL_Cached_familyKeyCheckC mode fe findQ d c us ds =
         CL_familyKeyCheck_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env findQ d c us ds)
Proof
  rpt gen_tac >> strip_tac >>
  asm_simp_tac (srw_ss()) [CL_Cached_familyKeyCheckC_def,
    CL_familyKeyCheck_CheckCM_def, CL_Cached_familyTelescopeC_eq,
    CL_Cached_checkSpineAtC_eq, CL_Expr_instLevelParams_spec, LET_THM]
QED

(* Lean: ConLeche.Cached.familyKeyChecksC_eq  Verify_Cached_IndPositivityC.lean:88 *)
Theorem CL_Cached_familyKeyChecksC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(findQ:CL_Name -> CL_ConstantInfo option) (d:num) (us:CL_Level list) (ds:CL_Expr list) (cs:CL_Name list).
       CL_Cached_familyKeyChecksC mode fe findQ d us ds cs =
         CL_familyKeyChecks_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env findQ d us ds cs)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> Induct_on `cs` >>
  asm_simp_tac (srw_ss()) [CL_Cached_familyKeyChecksC_def,
    CL_familyKeyChecks_CheckCM_def, CL_Cached_familyKeyCheckC_eq]
QED

(* Lean: ConLeche.Cached.nestHoleImgC_eq  Verify_Cached_IndPositivityC.lean:96 *)
Theorem CL_Cached_nestHoleImgC_eq:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list). CL_Cached_nestHoleImgC ctx prog = CL_nestHoleImg ctx prog
Proof
  gen_tac >> Induct_on `prog` >>
  rpt strip_tac >> simp [FUN_EQ_THM, CL_Cached_nestHoleImgC_def, CL_nestHoleImg_def,
        CL_Cached_replaceFVarsC_fun]
QED

(* Lean: ConLeche.Cached.nestCanonCrestC_eq  Verify_Cached_IndPositivityC.lean:103 *)
Theorem CL_Cached_nestCanonCrestC_eq:
  !(names:CL_Name list) (us:CL_Level list) (n:num) (cty:CL_Expr).
    CL_Cached_nestCanonCrestC names us n cty = CL_nestCanonCrest names us n cty
Proof
  simp [CL_Cached_nestCanonCrestC_def, CL_nestCanonCrest_def,
        CL_Expr_instPisWithC_eq, CL_Cached_replaceAppsC_fun]
QED

(* Lean: ConLeche.Cached.nestCrestC_eq  Verify_Cached_IndPositivityC.lean:107 *)
Theorem CL_Cached_nestCrestC_eq:
  !(names:CL_Name list) (us:CL_Level list) (ds:CL_Expr list) (holes:CL_Expr list) (cty:CL_Expr).
    CL_Cached_nestCrestC names us ds holes cty = CL_nestCrest names us ds holes cty
Proof
  simp [CL_Cached_nestCrestC_def, CL_nestCrest_def,
        CL_Cached_nestCanonCrestC_eq, CL_Cached_replaceFVarsC_fun]
QED

(* Lean: ConLeche.Cached.nestInstTypeC_eq  Verify_Cached_IndPositivityC.lean:111 *)
Theorem CL_Cached_nestInstTypeC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ctx:CL_NestCtx) (hi:num) (key:CL_NestKey).
       CL_Cached_nestInstTypeC mode ctx fe hi key =
         CL_nestInstType_CheckCM ctx (CL_Cached_sharedOpsC mode fe) fe.env hi key)
Proof
  rpt gen_tac >> strip_tac >>
  asm_simp_tac (srw_ss()) [CL_Cached_nestInstTypeC_def, CL_nestInstType_CheckCM_def,
    CL_Cached_familyTelescopeC_eq, CL_Expr_instPisWithC_eq,
    CL_Expr_instLevelParams_spec, CL_Expr_nestOccC_spec, LET_THM]
QED

(* Lean: ConLeche.Cached.nestFieldsC_eq  Verify_Cached_IndPositivityC.lean:116 *)
Theorem CL_Cached_nestFieldsC_eq:
  !(rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) (prog:CL_NestHole list) (base:num) (err:CL_CheckError) (nF:num) (j:num) (cur:CL_Expr) (st:CL_NestState).
    CL_Cached_nestFieldsC rec prog base err nF j cur st =
      CL_nestFields_CheckCM rec prog base err nF j cur st
Proof
  ntac 4 gen_tac >> Induct_on `nF` >> rpt gen_tac >> Cases_on `cur` >>
  simp [CL_Cached_nestFieldsC_def, CL_nestFields_CheckCM_def,
        CL_Expr_instantiate1C_spec]
QED
