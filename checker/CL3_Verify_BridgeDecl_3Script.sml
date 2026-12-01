Theory CL3_Verify_BridgeDecl_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_Name CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env
  CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT3_Kernel_Inductives_StructParts CLT3_Kernel_Env CLT_Kernel_ExprOps
  CL_Kernel_ExprOps_1 CLT3_Kernel_CheckerBase CLT3_Kernel_Inductives_SumInstall
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Level CLT3_Kernel_Core CLT3_Kernel_CoreDefs CLT3_Kernel_Level
  CLT3_Kernel_TrustAxioms CLT3_Kernel_Basis_Names CLT3_Kernel_FEnv CLT3_Kernel_Inductives_FieldTele
  CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_RecCheck CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_Inductives_Positivity_1
  CL3_Kernel_Inductives_SumInstall_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_StructInstall_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_DeclCheck_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem bridgeDecl_apply_if[local]:
  (if p then f else g) x = (if p then f x else g x)
Proof
  Cases_on `p` >> simp []
QED

Theorem bridgeDecl_uncurry[local]:
  UNCURRY f p = f (FST p) (SND p)
Proof
  Cases_on `p` >> simp []
QED

val bridgeDecl_atF =
  [CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
   bridgeDecl_apply_if, bridgeDecl_uncurry, CL_unwrapOr_atF]

(* Lean: ConLeche.nestUniform_datF  Verify_BridgeDecl.lean:370 *)
Theorem CL_nestUniform_datF:
  !(ctx:CL_NestCtx) (ctorss:(CL_ConstantVal # num) list list) (FF:num).
    CL_nestUniform_FueledM ctx ctorss FF = CL_nestUniform_CheckM ctx ctorss
Proof
  rw [CL_nestUniform_FueledM_def, CL_nestUniform_CheckM_def] >>
  CASE_TAC >> simp bridgeDecl_atF
QED

(* Lean: ConLeche.checkSumCtor_datF  Verify_BridgeDecl.lean:377 *)
Theorem CL_checkSumCtor_datF:
  !(mode:CL_CheckMode) (env0:CL_Env) (env:CL_Env) (TT:CL_Name) (lps:CL_Name list) (nP:num) (nIdx:num) (rs:CL_Level) (isProp:bool) (large:bool) (cvC:CL_ConstantVal) (nF:num) (cvTa:CL_ConstantVal) (FF:num).
    CL_checkSumCtor_FueledM (CL_fueledOpsM mode) env0 env TT lps nP nIdx rs isProp large cvC nF cvTa FF =
      CL_checkSumCtor_CheckM (CL_fueledOps mode FF) env0 env TT lps nP nIdx rs isProp large cvC nF cvTa
Proof
  simp (bridgeDecl_atF @
    [CL_checkSumCtor_FueledM_def, CL_checkSumCtor_CheckM_def,
     CL_checkConstantVal_datF, CL_checkStructFieldSortsI_datF,
     CL_checkStructDomsAt_datF])
QED

(* Lean: ConLeche.checkSumCtors_datF  Verify_BridgeDecl.lean:389 *)
Theorem CL_checkSumCtors_datF:
  !(mode:CL_CheckMode) (env0:CL_Env) (env:CL_Env) (TT:CL_Name) (lps:CL_Name list) (nP:num) (nIdx:num) (rs:CL_Level) (isProp:bool) (large:bool) (cvTa:CL_ConstantVal) (FF:num) (cs:(CL_ConstantVal # num) list).
    CL_checkSumCtors_FueledM (CL_fueledOpsM mode) env0 env TT lps nP nIdx rs isProp large cvTa cs FF =
      CL_checkSumCtors_CheckM (CL_fueledOps mode FF) env0 env TT lps nP nIdx rs isProp large cvTa cs
Proof
  rpt gen_tac >> Induct_on `cs` >>
  simp (bridgeDecl_atF @
    [CL_checkSumCtors_FueledM_def, CL_checkSumCtors_CheckM_def, CL_checkSumCtor_datF])
QED

(* Lean: ConLeche.checkBlockTele_datF  Verify_BridgeDecl.lean:409 *)
Theorem CL_checkBlockTele_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (nP:num) (ms:CL_MemberShape) (FF:num).
    CL_checkBlockTele_FueledM (CL_fueledOpsM mode) env nP ms FF =
      CL_checkBlockTele_CheckM (CL_fueledOps mode FF) env nP ms
Proof
  simp (bridgeDecl_atF @
    [CL_checkBlockTele_FueledM_def, CL_checkBlockTele_CheckM_def,
     CL_checkConstantVal_datF, CL_checkSumTele_datF])
QED

(* Lean: ConLeche.checkBlockTeles_datF  Verify_BridgeDecl.lean:416 *)
Theorem CL_checkBlockTeles_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (nP:num) (FF:num) (mss:CL_MemberShape list).
    CL_checkBlockTeles_FueledM (CL_fueledOpsM mode) env nP mss FF =
      CL_checkBlockTeles_CheckM (CL_fueledOps mode FF) env nP mss
Proof
  rpt gen_tac >> Induct_on `mss` >>
  simp (bridgeDecl_atF @
    [CL_checkBlockTeles_FueledM_def, CL_checkBlockTeles_CheckM_def, CL_checkBlockTele_datF])
QED

(* Lean: ConLeche.checkBlockDomsAt_datF  Verify_BridgeDecl.lean:426 *)
Theorem CL_checkBlockDomsAt_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (off:num) (fvs:CL_Expr list) (doms:CL_Expr list) (FF:num) (j:num).
    CL_checkBlockDomsAt_FueledM (CL_fueledOpsM mode) env off fvs doms j FF =
      CL_checkBlockDomsAt_CheckM (CL_fueledOps mode FF) env off fvs doms j
Proof
  rpt gen_tac >> Induct_on `j` >>
  simp (bridgeDecl_atF @
    [CL_checkBlockDomsAt_FueledM_def, CL_checkBlockDomsAt_CheckM_def,
     CL_fueledOpsM_isDefEq_atF])
QED

(* Lean: ConLeche.checkBlockAgree_datF  Verify_BridgeDecl.lean:437 *)
Theorem CL_checkBlockAgree_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (nP:num) (cvTa0:CL_ConstantVal) (s0:CL_Level) (FF:num) (cvs:(CL_ConstantVal # CL_Level) list).
    CL_checkBlockAgree_FueledM (CL_fueledOpsM mode) env nP cvTa0 s0 cvs FF =
      CL_checkBlockAgree_CheckM (CL_fueledOps mode FF) env nP cvTa0 s0 cvs
Proof
  rpt gen_tac >> Induct_on `cvs` >-
    simp (bridgeDecl_atF @ [CL_checkBlockAgree_FueledM_def, CL_checkBlockAgree_CheckM_def]) >>
  gen_tac >> PairCases_on `h` >>
  simp (bridgeDecl_atF @
    [CL_checkBlockAgree_FueledM_def, CL_checkBlockAgree_CheckM_def,
     CL_checkBlockDomsAt_datF, CL_liftFueled_atF])
QED

(* Lean: ConLeche.checkBlockInds_datF  Verify_BridgeDecl.lean:449 *)
Theorem CL_checkBlockInds_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (isRec:bool) (FF:num).
    CL_checkBlockInds_FueledM (CL_fueledOpsM mode) env p isRec FF =
      CL_checkBlockInds_CheckM (CL_fueledOps mode FF) env p isRec
Proof
  rpt gen_tac >> Cases_on `p.members` >>
  simp (bridgeDecl_atF @
    [CL_checkBlockInds_FueledM_def, CL_checkBlockInds_CheckM_def,
     CL_checkBlockTele_datF, CL_checkBlockTeles_datF, CL_checkBlockAgree_datF])
QED

(* Lean: ConLeche.checkBlockCtors_datF  Verify_BridgeDecl.lean:458 *)
Theorem CL_checkBlockCtors_datF:
  !(mode:CL_CheckMode) (env0:CL_Env) (env:CL_Env) (p:CL_BlockShape) (FF:num) (l:CL_MemberShape list).
    CL_checkBlockCtors_FueledM (CL_fueledOpsM mode) env0 env p l FF =
      CL_checkBlockCtors_CheckM (CL_fueledOps mode FF) env0 env p l
Proof
  rpt gen_tac >> Induct_on `l` >>
  simp (bridgeDecl_atF @
    [CL_checkBlockCtors_FueledM_def, CL_checkBlockCtors_CheckM_def, CL_checkSumCtors_datF])
QED

(* Lean: ConLeche.checkBlockIdxSorts_datF  Verify_BridgeDecl.lean:469 *)
Theorem CL_checkBlockIdxSorts_datF:
  !(mode:CL_CheckMode) (env1:CL_Env) (p:CL_BlockShape) (FF:num) (l:CL_MemberShape list).
    CL_checkBlockIdxSorts_FueledM (CL_fueledOpsM mode) env1 p l FF =
      CL_checkBlockIdxSorts_CheckM (CL_fueledOps mode FF) env1 p l
Proof
  rpt gen_tac >> Induct_on `l` >>
  simp (bridgeDecl_atF @
    [CL_checkBlockIdxSorts_FueledM_def, CL_checkBlockIdxSorts_CheckM_def,
     CL_checkStructFieldSortsI_datF])
QED

Theorem bridgeDecl_bind_throw[local]:
  CL_FueledM_bind (CL_FueledM_throw e) f = CL_FueledM_throw e
Proof
  simp [FUN_EQ_THM, CL_FueledM_bind_def, CL_FueledM_throw_def, CL_Except_bind_simps]
QED

(* Lean: ConLeche.checkConstantValF_datF  Verify_BridgeDecl.lean:498 *)
Theorem CL_checkConstantValF_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(cv:CL_ConstantVal) (FF:num) (a:bool) (b:bool) (c:bool).
       CL_checkConstantValF_FueledM (CL_fueledOpsM mode) fe cv a b c FF =
         CL_checkConstantValF_CheckM (CL_fueledOps mode FF) fe cv a b c)
Proof
  simp (bridgeDecl_atF @
    [CL_checkConstantValF_FueledM_def, CL_checkConstantValF_CheckM_def,
     bridgeDecl_bind_throw, CL_Except_bind_simps,
     CL_fueledOpsM_inferType_atF, CL_fueledOpsM_ensureSort_atF,
     CL_fueledOpsM_isDefEq_atF, CL_fueledOpsM_whnf_atF, CL_liftFueled_atF])
QED

(* Lean: ConLeche.targetOutsideInst_datF  Verify_BridgeDecl.lean:504 *)
Theorem CL_targetOutsideInst_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(II:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (FF:num).
       CL_targetOutsideInst_FueledM (CL_fueledOpsM mode) fe II us ds FF =
         CL_targetOutsideInst_CheckM (CL_fueledOps mode FF) fe II us ds)
Proof
  rpt strip_tac >>
  Cases_on `CL_FEnv_findQ fe II` >> gvs [CL_targetOutsideInst_FueledM_def,
    CL_targetOutsideInst_CheckM_def, CL_FueledM_throw_def] >>
  Cases_on `x` >> gvs (bridgeDecl_atF @ [CL_familyTelescope_datF]) >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> gen_tac >>
  CASE_TAC >> simp bridgeDecl_atF >> CASE_TAC >> simp bridgeDecl_atF
QED

(* Lean: ConLeche.targetParamsDefEq_datF  Verify_BridgeDecl.lean:518 *)
Theorem CL_targetParamsDefEq_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (d:num) (absM:CL_Expr -> CL_Expr) (pfvs:CL_Expr list) (FF:num) (ass:CL_Expr list) (bs:CL_Expr list).
    CL_targetParamsDefEq_FueledM (CL_fueledOpsM mode) env d absM pfvs ass bs FF =
      CL_targetParamsDefEq_CheckM (CL_fueledOps mode FF) env d absM pfvs ass bs
Proof
  ntac 6 gen_tac >> Induct_on `ass` >> rpt gen_tac >> Cases_on `bs` >>
  simp (bridgeDecl_atF @
    [CL_targetParamsDefEq_FueledM_def, CL_targetParamsDefEq_CheckM_def,
     CL_fueledOpsM_inferType_atF, CL_fueledOpsM_isDefEq_atF])
QED

(* Lean: ConLeche.targetClassMatch_datF  Verify_BridgeDecl.lean:532 *)
Theorem CL_targetClassMatch_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (pfvs:CL_Expr list) (us:CL_Level list) (ds:CL_Expr list) (lvls:CL_Level list) (eds:CL_Expr list) (FF:num).
    CL_targetClassMatch_FueledM (CL_fueledOpsM mode) env p formerTys pfvs us ds lvls eds FF =
      CL_targetClassMatch_CheckM (CL_fueledOps mode FF) env p formerTys pfvs us ds lvls eds
Proof
  simp (bridgeDecl_atF @
    [CL_targetClassMatch_FueledM_def, CL_targetClassMatch_CheckM_def,
     CL_targetParamsDefEq_datF])
QED
