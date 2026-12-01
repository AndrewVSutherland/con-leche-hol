Theory CL3_Verify_Cached_IndRecC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Cached_ExprOpsC CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Level CLT3_Cached_IndRec CLT_Kernel_Env
  CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_GenRec CLT_Kernel_ExprOps CLT3_Kernel_Inductives_ClassRead
  CLT_Kernel_Name CLT3_Cached_CoreC CLT3_Kernel_Error CLT3_Kernel_Env CLT3_Kernel_FEnv CLT3_Cached_CheckerC
  CLT3_Kernel_Core CLT3_Kernel_ExprOps CLT3_Kernel_CheckerBase CLT3_Cached_StateC
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_Positivity CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4
  CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8
  CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12
  CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16
  CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Cached_IndWalksC_1 CL3_Verify_Cached_IndWalksC_2
  CL3_Kernel_Inductives_GenRec_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.targetCtorAtC_eq  Verify_Cached_IndRecC.lean:31 *)
Theorem CL_Cached_targetCtorAtC_eq:
  !(M:CL_TargetMajor) (c:CL_ConstantVal). CL_Cached_targetCtorAtC M c = CL_targetCtorAt M c
Proof
  rpt gen_tac >> Cases_on `M.member` >>
  simp [CL_Cached_targetCtorAtC_def, CL_targetCtorAt_def, CL_Expr_instLevelParams_spec]
QED

(* Lean: ConLeche.Cached.ClassGen.majorC_eq  Verify_Cached_IndRecC.lean:36 *)
Theorem CL_Cached_ClassGen_majorC_eq:
  !(g:CL_ClassGen) (c:num) (d:num). CL_ClassGen_majorC g c d = CL_ClassGen_major g c d
Proof
  simp [CL_ClassGen_majorC_def, CL_ClassGen_major_def,
        CL_Expr_instPisWithC_eq, CL_Cached_openPisAtFvarsC_eq]
QED

(* Lean: ConLeche.Cached.ClassGen.motiveTyC_eq  Verify_Cached_IndRecC.lean:39 *)
Theorem CL_Cached_ClassGen_motiveTyC_eq:
  !(g:CL_ClassGen) (c:num) (d:num). CL_ClassGen_motiveTyC g c d = CL_ClassGen_motiveTy g c d
Proof
  simp [CL_ClassGen_motiveTyC_def, CL_ClassGen_motiveTy_def,
        CL_Cached_ClassGen_majorC_eq, CL_Expr_closeTelescopeC_eq, LET_THM]
QED

(* Lean: ConLeche.Cached.ClassGen.ihPartsC_eq  Verify_Cached_IndRecC.lean:42 *)
Theorem CL_Cached_ClassGen_ihPartsC_eq:
  !(g:CL_ClassGen) (t:num) (tele:num) (w:CL_Expr) (d:num).
    CL_ClassGen_ihPartsC g t tele w d = CL_ClassGen_ihParts g t tele w d
Proof
  simp [CL_ClassGen_ihPartsC_def, CL_ClassGen_ihParts_def,
        CL_Cached_openPisAtFvarsC_eq, CL_Expr_getAppArgsC_spec, LET_THM]
QED

(* Lean: ConLeche.Cached.ClassGen.minorTyC_eq  Verify_Cached_IndRecC.lean:46 *)
Theorem CL_Cached_ClassGen_minorTyC_eq:
  !(g:CL_ClassGen) (c:num) (x:CL_ClassCtor) (d:num).
    CL_ClassGen_minorTyC g c x d = CL_ClassGen_minorTy g c x d
Proof
  simp [CL_ClassGen_minorTyC_def, CL_ClassGen_minorTy_def,
        CL_Cached_openPisAtFvarsC_eq, CL_Expr_targetPiDomsWithC_eq,
        CL_Cached_ClassGen_ihPartsC_eq, CL_Expr_closeTelescopeC_eq,
        CL_Expr_getAppArgsC_spec, LET_THM]
QED

(* Lean: ConLeche.Cached.ClassGen.prefixBindersC_eq  Verify_Cached_IndRecC.lean:52 *)
Theorem CL_Cached_ClassGen_prefixBindersC_eq:
  !(g:CL_ClassGen). CL_ClassGen_prefixBindersC g = CL_ClassGen_prefixBinders g
Proof
  simp [CL_ClassGen_prefixBindersC_def, CL_ClassGen_prefixBinders_def,
        CL_Cached_ClassGen_motiveTyC_eq, CL_Cached_ClassGen_minorTyC_eq, LET_THM]
QED

(* Lean: ConLeche.Cached.classGenRecTyC_eq  Verify_Cached_IndRecC.lean:57 *)
Theorem CL_Cached_classGenRecTyC_eq:
  !(g:CL_ClassGen) (c:num). CL_Cached_classGenRecTyC g c = CL_classGenRecTy g c
Proof
  simp [CL_Cached_classGenRecTyC_def, CL_classGenRecTy_def,
        CL_Cached_ClassGen_majorC_eq, CL_Expr_closeTelescopeC_eq, LET_THM]
QED

(* Lean: ConLeche.Cached.classGenRuleC_eq  Verify_Cached_IndRecC.lean:60 *)
Theorem CL_Cached_classGenRuleC_eq:
  !(g:CL_ClassGen) (recOf:num -> CL_Name option) (rlvls:CL_Level list) (c:num) (x:CL_ClassCtor).
    CL_Cached_classGenRuleC g recOf rlvls c x = CL_classGenRule g recOf rlvls c x
Proof
  simp [CL_Cached_classGenRuleC_def, CL_classGenRule_def,
        CL_Cached_openPisAtFvarsC_eq, CL_Expr_targetPiDomsWithC_eq,
        CL_Cached_ClassGen_ihPartsC_eq, CL_Expr_closeLamsC_eq, LET_THM]
QED

(* Lean: ConLeche.Cached.targetCanonParamsC_eq  Verify_Cached_IndRecC.lean:68 *)
Theorem CL_Cached_targetCanonParamsC_eq:
  !(pfvs:CL_Expr list) (e:CL_Expr). CL_Cached_targetCanonParamsC pfvs e = CL_targetCanonParams pfvs e
Proof
  simp [CL_Cached_targetCanonParamsC_def, CL_targetCanonParams_def,
        CL_Expr_replaceFVarsC_spec]
QED

(* Lean: ConLeche.Cached.eraseFVarTysC_eq  Verify_Cached_IndRecC.lean:72 *)
Theorem CL_Cached_eraseFVarTysC_eq:
  CL_Cached_eraseFVarTysC = CL_Expr_eraseFVarTys
Proof
  simp [FUN_EQ_THM, CL_Cached_eraseFVarTysC_def, CL_Expr_eraseFVarTys_def,
        CL_Expr_replaceFVarsC_spec]
QED

(* Lean: ConLeche.Cached.targetParamsDefEqC_eq  Verify_Cached_IndRecC.lean:76 *)
Theorem CL_Cached_targetParamsDefEqC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(d:num) (names:CL_Name list) (lvls:CL_Level list) (holes:CL_Expr list) (pfvs:CL_Expr list) (ass:CL_Expr list) (bs:CL_Expr list).
       CL_Cached_targetParamsDefEqC mode fe d names lvls holes pfvs ass bs =
         CL_targetParamsDefEq_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env d
           (CL_targetAbs names lvls holes)
           pfvs
           ass
           bs)
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> qid_spec_tac `bs` >>
  Induct_on `ass` >> Cases_on `bs` >>
  simp [CL_Cached_targetParamsDefEqC_def, CL_targetParamsDefEq_CheckCM_def,
        CL_Expr_targetAbsC_spec, CL_Cached_targetCanonParamsC_eq,
        CL_Cached_sharedOpsC_def, CL_Cached_opI_def, CL_Cached_opB_def, LET_THM]
QED

(* Lean: ConLeche.Cached.targetClassMatchC_eq  Verify_Cached_IndRecC.lean:88 *)
Theorem CL_Cached_targetClassMatchC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (formerTys:CL_Expr list) (pfvs:CL_Expr list) (us:CL_Level list) (ds:CL_Expr list) (lvls:CL_Level list) (eds:CL_Expr list).
       CL_Cached_targetClassMatchC mode fe p formerTys pfvs us ds lvls eds =
         CL_targetClassMatch_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env p formerTys pfvs us ds lvls eds)
Proof
  rw [CL_Cached_targetClassMatchC_def, CL_targetClassMatch_CheckCM_def,
      CL_Cached_targetParamsDefEqC_eq]
QED

(* Lean: ConLeche.Cached.targetMajorNfsC_eq  Verify_Cached_IndRecC.lean:95 *)
Theorem CL_Cached_targetMajorNfsC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (formerTys:CL_Expr list) (pfvs:CL_Expr list) (us:CL_Level list) (ds:CL_Expr list) (ctors:(CL_ConstantVal # num) list) (tbl:CL_NestCtorNf list).
       CL_Cached_targetMajorNfsC mode fe p formerTys pfvs us ds ctors tbl =
         CL_targetMajorNfs_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env p formerTys pfvs us ds ctors tbl)
Proof
  rpt strip_tac >> Induct_on `tbl` >>
  simp [CL_Cached_targetMajorNfsC_def, CL_targetMajorNfs_CheckCM_def,
        CL_Cached_targetClassMatchC_eq]
QED

(* Lean: ConLeche.Cached.targetK53C_eq  Verify_Cached_IndRecC.lean:105 *)
Theorem CL_Cached_targetK53C_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (formerTys:CL_Expr list) (Mc:CL_TargetMajor) (tele:CL_Expr list) (majDom:CL_Expr) (f:CL_Expr).
       CL_Cached_targetK53C mode fe p formerTys Mc tele majDom f =
         CL_targetK53_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env p formerTys Mc tele majDom f)
Proof
  rw [CL_Cached_targetK53C_def, CL_targetK53_CheckCM_def,
      CL_Cached_eraseFVarTysC_eq, CL_Expr_getAppArgsC_spec, CL_Expr_nestOccC_spec,
      CL_Cached_targetClassMatchC_eq]
QED
