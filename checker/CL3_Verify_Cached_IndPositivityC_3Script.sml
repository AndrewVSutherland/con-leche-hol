Theory CL3_Verify_Cached_IndPositivityC_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT3_Cached_IndPositivity CLT_Kernel_Expr CLT_Kernel_Name
  CLT3_Kernel_Env CLT3_Kernel_FEnv CLT3_Cached_CheckerC CLT_Kernel_Env CLT3_Cached_StateC CLT3_Cached_ExprOpsC
  CLT3_Cached_CoreC CLT3_Kernel_ExprOps CLT_Kernel_Level CLT3_Kernel_Core CL_Kernel_ExprOps_1 CLT3_Kernel_CheckerBase
  CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_BlockInstall
  CLT3_Kernel_Inductives_RecCheck CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Cached_IndWalksC_1
  CL3_Verify_Cached_IndWalksC_2 CL3_Kernel_Inductives_SumInstall_1 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Verify_Cached_GuardsC_1 CL3_Verify_Cached_GuardsC_2 CL3_Verify_Cached_GuardsC_3
  CL3_Verify_Cached_GuardsC_4 CL3_Verify_Cached_GuardsC_5 CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Cached_IndPositivityC_1 CL3_Verify_Cached_IndPositivityC_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.nestRootC_eq  Verify_Cached_IndPositivityC.lean:228 *)
Theorem CL_Cached_nestRootC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ctx:CL_NestCtx) (holes:CL_Expr list) (css:(CL_ConstantVal # num) list list) (st:CL_NestState).
       CL_Cached_nestRootC mode fe ctx holes css st =
         CL_nestRoot_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env ctx holes css st)
Proof
  rpt strip_tac >> qid_spec_tac `st` >> Induct_on `css` >>
  simp [CL_Cached_nestRootC_def, CL_nestRoot_CheckCM_def,
        CL_Cached_whnfWalkFuelC_eq, CL_Cached_nestPosC_eq, CL_Cached_nestCtorsC_eq]
QED

(* Lean: ConLeche.Cached.nestSeedOfC_eq  Verify_Cached_IndPositivityC.lean:236 *)
Theorem CL_Cached_nestSeedOfC_eq:
  !(ctx:CL_NestCtx). CL_Cached_nestSeedOfC ctx = CL_nestSeedOf ctx
Proof
  simp [FUN_EQ_THM, CL_Cached_nestSeedOfC_def, CL_nestSeedOf_def,
        CL_Expr_replaceAppsC_spec, CL_Expr_replaceFVarsC_spec]
QED

(* Lean: ConLeche.Cached.nestSeedsC_eq  Verify_Cached_IndPositivityC.lean:240 *)
Theorem CL_Cached_nestSeedsC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ctx:CL_NestCtx) (ks:(CL_NestKey # num) list) (st:CL_NestState).
       CL_Cached_nestSeedsC mode fe ctx ks st =
         CL_nestSeeds_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env ctx ks st)
Proof
  rpt strip_tac >> qid_spec_tac `st` >> Induct_on `ks` >>
  TRY (gen_tac >> PairCases_on `h`) >>
  simp [CL_Cached_nestSeedsC_def, CL_nestSeeds_CheckCM_def,
        CL_Cached_whnfWalkFuelC_eq, CL_Cached_nestInstTypeC_eq,
        CL_Cached_nestPosC_eq, CL_Cached_nestContKeyC_eq]
QED

(* The T2 and T3 copies of fvarTypeD have the same equations. *)
Theorem fvarTypeD_agree[local]:
  !e. CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD e = CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD e
Proof
  Cases >> simp [CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def,
                 CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.Cached.checkStructFieldSortsIC_eq  Verify_Cached_IndPositivityC.lean:247 *)
Theorem CL_Cached_checkStructFieldSortsIC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(isProp:bool) (large:bool) (s:CL_Level) (nP:num) (fvs:CL_Expr list) (idxArgs:CL_Expr list) (j:num).
       CL_Cached_checkStructFieldSortsIC mode fe isProp large s nP fvs idxArgs j =
         CL_checkStructFieldSortsI_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env isProp large s nP fvs
           idxArgs
           j)
Proof
  rpt strip_tac >> qid_spec_tac `large` >> qid_spec_tac `isProp` >> Induct_on `j` >>
  simp [CL_Cached_checkStructFieldSortsIC_def, CL_checkStructFieldSortsI_CheckCM_def] >>
  simp [CL_Cached_sharedOpsC_def, CL_Cached_opI_def, CL_Cached_opS_def,
        CL_StateT_bind_throw, fvarTypeD_agree]
QED

(* Lean: ConLeche.Cached.checkAbsCtorSortsC_eq  Verify_Cached_IndPositivityC.lean:257 *)
Theorem CL_Cached_checkAbsCtorSortsC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ctx:CL_NestCtx) (cs:(CL_ConstantVal # num) list) (os:(CL_NestFieldKind list # CL_Expr) list).
       CL_Cached_checkAbsCtorSortsC mode fe ctx cs os =
         CL_checkAbsCtorSorts_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env ctx cs os)
Proof
  rpt strip_tac >> qid_spec_tac `os` >> Induct_on `cs` >> Cases_on `os` >>
  simp [CL_Cached_checkAbsCtorSortsC_def, CL_checkAbsCtorSorts_CheckCM_def,
        CL_Expr_allLevelParamsDefinedC_spec, CL_Cached_openPisAtFvarsC_eq,
        CL_Cached_checkStructFieldSortsIC_eq, CL_StateT_bind_throw]
QED

(* Lean: ConLeche.Cached.checkAbsCtorSortsAllC_eq  Verify_Cached_IndPositivityC.lean:266 *)
Theorem CL_Cached_checkAbsCtorSortsAllC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ctx:CL_NestCtx) (css:(CL_ConstantVal # num) list list) (oss:(CL_NestFieldKind list # CL_Expr) list list).
       CL_Cached_checkAbsCtorSortsAllC mode fe ctx css oss =
         CL_checkAbsCtorSortsAll_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env ctx css oss)
Proof
  rpt strip_tac >> qid_spec_tac `oss` >> Induct_on `css` >> Cases_on `oss` >>
  simp [CL_Cached_checkAbsCtorSortsAllC_def, CL_checkAbsCtorSortsAll_CheckCM_def,
        CL_Cached_checkAbsCtorSortsC_eq]
QED

(* Lean: ConLeche.Cached.blockNestCtxC_eq  Verify_Cached_IndPositivityC.lean:276 *)
Theorem CL_Cached_blockNestCtxC_eq:
  !(p:CL_BlockShape) (findQ:CL_Name -> CL_ConstantInfo option).
    CL_Cached_blockNestCtxC p findQ = CL_blockNestCtx_CheckCM p findQ
Proof
  simp [CL_Cached_blockNestCtxC_def, CL_blockNestCtx_CheckCM_def,
        CL_Cached_openPisAtFvarsC_eq, CL_Cached_nestHolesC_eq]
QED

(* Lean: ConLeche.Cached.classSeedsC_eq  Verify_Cached_IndPositivityC.lean:281 *)
Theorem CL_Cached_classSeedsC_eq:
  !(ctx:CL_NestCtx) (holes:CL_Expr list) (Ms:CL_TargetMajor list).
    CL_Cached_classSeedsC ctx holes Ms = CL_classSeeds ctx holes Ms
Proof
  simp [CL_Cached_classSeedsC_def, CL_classSeeds_def, CL_Cached_nestSeedOfC_eq]
QED

(* Lean: ConLeche.Cached.checkBlockPositivityC_eq  Verify_Cached_IndPositivityC.lean:286 *)
Theorem CL_Cached_checkBlockPositivityC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(findQ:CL_Name -> CL_ConstantInfo option) (p:CL_BlockShape).
       CL_Cached_checkBlockPositivityC mode fe findQ p =
         CL_checkBlockPositivity_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env findQ p)
Proof
  rpt strip_tac >>
  simp [CL_Cached_checkBlockPositivityC_def, CL_checkBlockPositivity_CheckCM_def,
        CL_Cached_blockNestCtxC_eq, CL_Cached_nestUniformC_eq, CL_Cached_nestRootC_eq,
        CL_Cached_checkAbsCtorSortsAllC_eq]
QED
