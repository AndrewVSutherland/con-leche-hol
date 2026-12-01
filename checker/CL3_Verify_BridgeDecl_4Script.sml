Theory CL3_Verify_BridgeDecl_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Level CLT3_Kernel_Inductives_RecCheck
  CLT_Kernel_Basis_Names CLT_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Kernel_Core CLT3_Kernel_CheckerBase
  CLT3_Kernel_ExprOps CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Name CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_FieldTele CL_Kernel_ExprOps_1
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Kernel_Inductives_BlockTail_1 CL3_Kernel_Inductives_StructInstall_1 CL3_Kernel_Inductives_SumInstall_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_GenRec_1 CL3_Verify_BridgeDecl_1
  CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem bd4_option_apply:
  (case x of NONE => y | SOME a => z a) f =
  (case x of NONE => y f | SOME a => z a f)
Proof
  Cases_on `x` >> simp []
QED

Theorem bd4_pair_apply:
  (case x of (a,b) => z a b) f = (case x of (a,b) => z a b f)
Proof
  Cases_on `x` >> simp []
QED

(* Lean: ConLeche.targetMajorNfs_datF  Verify_BridgeDecl.lean:539 *)
Theorem CL_targetMajorNfs_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (pfvs:CL_Expr list) (us:CL_Level list) (ds:CL_Expr list) (ctors:(CL_ConstantVal # num) list) (FF:num) (es:CL_NestCtorNf list).
    CL_targetMajorNfs_FueledM (CL_fueledOpsM mode) env p formerTys pfvs us ds ctors es FF =
      CL_targetMajorNfs_CheckM (CL_fueledOps mode FF) env p formerTys pfvs us ds ctors es
Proof
  Induct_on `es` >> simp [CL_targetMajorNfs_FueledM_def, CL_targetMajorNfs_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def, COND_RATOR, bd4_option_apply, bd4_pair_apply, UNCURRY, LET_THM,
        CL_targetClassMatch_datF]
QED

(* Lean: ConLeche.targetMajorOf_datF  Verify_BridgeDecl.lean:550 *)
Theorem CL_targetMajorOf_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (pfvs:CL_Expr list) (fvs:CL_Expr list) (mty:CL_Expr) (FF:num).
       CL_targetMajorOf_FueledM (CL_fueledOpsM mode) fe p pfvs fvs mty FF =
         CL_targetMajorOf_CheckM (CL_fueledOps mode FF) fe p pfvs fvs mty)
Proof
  rpt strip_tac >> simp [CL_targetMajorOf_FueledM_def, CL_targetMajorOf_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def, COND_RATOR, bd4_option_apply, bd4_pair_apply, UNCURRY, LET_THM,
        CL_unwrapOr_atF, CL_liftFueled_atF, CL_targetOutsideInst_datF, CL_Except_bind_simps]
  >> Cases_on `CL_Expr_getAppFn mty`
  >> gvs [bd4_option_apply, bd4_pair_apply, UNCURRY, COND_RATOR,
          CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
          CL_unwrapOr_atF, CL_liftFueled_atF, CL_targetOutsideInst_datF,
          CL_Except_bind_simps, LET_THM]
QED

(* Lean: ConLeche.targetPinTys_datF  Verify_BridgeDecl.lean:561 *)
Theorem CL_targetPinTys_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (d:num) (FF:num) (xs:CL_Expr list).
    CL_targetPinTys_FueledM (CL_fueledOpsM mode) env d xs FF =
      CL_targetPinTys_CheckM (CL_fueledOps mode FF) env d xs
Proof
  Induct_on `xs` >> simp [CL_targetPinTys_FueledM_def, CL_targetPinTys_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def, COND_RATOR, bd4_option_apply, bd4_pair_apply, UNCURRY, LET_THM,
        CL_fueledOpsM_inferType_atF]
QED

(* Lean: ConLeche.targetMajorPins_datF  Verify_BridgeDecl.lean:569 *)
Theorem CL_targetMajorPins_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rP:num) (M:CL_TargetMajor) (FF:num).
       CL_targetMajorPins_FueledM (CL_fueledOpsM mode) fe rP M FF =
         CL_targetMajorPins_CheckM (CL_fueledOps mode FF) fe rP M)
Proof
  simp [CL_targetMajorPins_FueledM_def, CL_targetMajorPins_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def, COND_RATOR, bd4_option_apply, bd4_pair_apply, UNCURRY, LET_THM,
        CL_targetPinTys_datF, CL_familyKeyCheck_datF]
QED

(* Lean: ConLeche.targetRecPins_datF  Verify_BridgeDecl.lean:578 *)
Theorem CL_targetRecPins_datF:
  !(p:CL_BlockShape) (block:CL_ConstantInfo list) (FF:num).
    CL_targetRecPins_FueledM p block FF = CL_targetRecPins_CheckM p block
Proof
  simp [CL_targetRecPins_FueledM_def, CL_targetRecPins_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def, COND_RATOR, bd4_option_apply, bd4_pair_apply, UNCURRY, LET_THM,
        CL_Except_bind_simps]
QED

(* Lean: ConLeche.targetK53_datF  Verify_BridgeDecl.lean:583 *)
Theorem CL_targetK53_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (Mc:CL_TargetMajor) (tele:CL_Expr list) (majDom:CL_Expr) (f:CL_Expr) (FF:num).
    CL_targetK53_FueledM (CL_fueledOpsM mode) env p formerTys Mc tele majDom f FF =
      CL_targetK53_CheckM (CL_fueledOps mode FF) env p formerTys Mc tele majDom f
Proof
  rpt gen_tac >> Cases_on `CL_Expr_stripPis (LENGTH tele) f` >>
  simp [CL_targetK53_FueledM_def, CL_targetK53_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def, COND_RATOR, bd4_option_apply, bd4_pair_apply, UNCURRY, LET_THM,
        CL_targetClassMatch_datF]
  >> PairCases_on `x` >> simp [COND_RATOR] >>
  Cases_on `CL_Expr_getAppFn x1` >> simp [COND_RATOR, CL_FueledM_pure_def] >>
  Cases_on `CL_Expr_getAppFn majDom` >>
  simp [COND_RATOR, CL_FueledM_pure_def, CL_targetClassMatch_datF]
QED

(* Lean: ConLeche.checkBlockTables_datF  Verify_BridgeDecl.lean:591 *)
Theorem CL_checkBlockTables_datF:
  !(env:CL_Env) (FF:num) (Q:CL_ProjTable list).
    CL_checkBlockTables_FueledM env Q FF = CL_checkBlockTables_CheckM env Q
Proof
  Induct_on `Q` >> simp [CL_checkBlockTables_FueledM_def, CL_checkBlockTables_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def, COND_RATOR, bd4_option_apply, bd4_pair_apply, UNCURRY, LET_THM,
        CL_checkStructProjTable_datF]
QED

(* Lean: ConLeche.checkAbsCtorSorts_datF  Verify_BridgeDecl.lean:602 *)
Theorem CL_checkAbsCtorSorts_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (ctx:CL_NestCtx) (FF:num) (cs:(CL_ConstantVal # num) list) (os:(CL_NestFieldKind list # CL_Expr) list).
    CL_checkAbsCtorSorts_FueledM (CL_fueledOpsM mode) env ctx cs os FF =
      CL_checkAbsCtorSorts_CheckM (CL_fueledOps mode FF) env ctx cs os
Proof
  Induct_on `cs` >> rpt gen_tac >> Cases_on `os` >>
  simp [CL_checkAbsCtorSorts_FueledM_def, CL_checkAbsCtorSorts_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def, COND_RATOR, bd4_option_apply, bd4_pair_apply, UNCURRY, LET_THM,
        CL_unwrapOr_atF, CL_checkStructFieldSortsI_datF, CL_Except_bind_simps]
QED

(* Lean: ConLeche.checkAbsCtorSortsAll_datF  Verify_BridgeDecl.lean:614 *)
Theorem CL_checkAbsCtorSortsAll_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (ctx:CL_NestCtx) (FF:num) (css:(CL_ConstantVal # num) list list) (oss:(CL_NestFieldKind list # CL_Expr) list list).
    CL_checkAbsCtorSortsAll_FueledM (CL_fueledOpsM mode) env ctx css oss FF =
      CL_checkAbsCtorSortsAll_CheckM (CL_fueledOps mode FF) env ctx css oss
Proof
  Induct_on `css` >> rpt gen_tac >> Cases_on `oss` >>
  simp [CL_checkAbsCtorSortsAll_FueledM_def, CL_checkAbsCtorSortsAll_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def, COND_RATOR, bd4_option_apply, bd4_pair_apply, UNCURRY, LET_THM,
        CL_checkAbsCtorSorts_datF]
QED

(* Evaluation at a fixed fuel only uses the callback at that fuel. *)
Theorem bd4_nestFields_eval:
  !rec FF prog base err nF j cur st.
    CL_nestFields_FueledM rec prog base err nF j cur st FF =
      CL_nestFields_CheckM (\a b c d e. rec a b c d e FF) prog base err nF j cur st
Proof
  Induct_on `nF` >> rpt gen_tac >> Cases_on `cur` >>
  simp [CL_nestFields_FueledM_def, CL_nestFields_CheckM_def,
        CL_FueledM_pure_def, CL_FueledM_throw_def, CL_FueledM_bind_def,
        CL_Except_bind_simps, COND_RATOR, UNCURRY, LET_THM]
QED

Theorem bd4_nestCtors_eval:
  !mode FF recC ctx env prog hi us ds names holes cs st.
    CL_nestCtors_FueledM ctx (CL_fueledOpsM mode) env recC prog hi us ds names holes cs st FF =
      CL_nestCtors_CheckM ctx (CL_fueledOps mode FF) env (\x a b c d e. recC x a b c d e FF) prog hi us ds names holes cs st
Proof
  Induct_on `cs` >> rpt gen_tac >> TRY (PairCases_on `h`) >>
  simp [CL_nestCtors_FueledM_def, CL_nestCtors_CheckM_def,
        CL_FueledM_pure_def, CL_FueledM_throw_def, CL_FueledM_bind_def,
        CL_Except_bind_simps, COND_RATOR, UNCURRY, LET_THM,
        CL_unwrapOr_atF, CL_fueledOpsM_inferType_atF, CL_fueledOpsM_ensureSort_atF, bd4_nestFields_eval]
QED

Theorem bd4_nestFrame_eval:
  !mode rec FF ctx env prog hi us ds nPc grp st.
    CL_nestFrame_FueledM ctx (CL_fueledOpsM mode) env rec prog hi us ds nPc grp st FF =
      CL_nestFrame_CheckM ctx (CL_fueledOps mode FF) env (\a b c d e. rec a b c d e FF) prog hi us ds nPc grp st
Proof
  simp [CL_nestFrame_FueledM_def, CL_nestFrame_CheckM_def,
        CL_FueledM_pure_def, CL_FueledM_throw_def, CL_FueledM_bind_def,
        CL_Except_bind_simps, COND_RATOR, UNCURRY, LET_THM,
        CL_familyKeyChecks_datF, CL_nestGroupCtors_datF, bd4_nestCtors_eval]
QED

Theorem bd4_nestContNew_eval:
  !mode rec FF ctx env prog kb n us ds nPc cty st.
    CL_nestContNew_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us ds nPc cty st FF =
      CL_nestContNew_CheckM ctx (CL_fueledOps mode FF) env (\a b c d e. rec a b c d e FF) prog kb n us ds nPc cty st
Proof
  simp [CL_nestContNew_FueledM_def, CL_nestContNew_CheckM_def,
        CL_FueledM_pure_def, CL_FueledM_throw_def, CL_FueledM_bind_def,
        CL_Except_bind_simps, COND_RATOR, UNCURRY, LET_THM,
        CL_nestGrowGroup_datF, bd4_nestFrame_eval]
QED

Theorem bd4_nestContKey_eval:
  !mode rec FF ctx env prog kb n us ds nPc cty st.
    CL_nestContKey_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us ds nPc cty st FF =
      CL_nestContKey_CheckM ctx (CL_fueledOps mode FF) env (\a b c d e. rec a b c d e FF) prog kb n us ds nPc cty st
Proof
  simp [CL_nestContKey_FueledM_def, CL_nestContKey_CheckM_def,
        CL_FueledM_pure_def, CL_FueledM_throw_def, CL_FueledM_bind_def,
        CL_Except_bind_simps, COND_RATOR, UNCURRY, LET_THM,
        bd4_nestContNew_eval]
QED

(* Lean: ConLeche.nestSeeds_datF  Verify_BridgeDecl.lean:624 *)
Theorem CL_nestSeeds_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (ctx:CL_NestCtx) (FF:num) (ks:(CL_NestKey # num) list) (st:CL_NestState).
    CL_nestSeeds_FueledM (CL_fueledOpsM mode) env ctx ks st FF =
      CL_nestSeeds_CheckM (CL_fueledOps mode FF) env ctx ks st
Proof
  Induct_on `ks` >> rpt gen_tac >> TRY (PairCases_on `h`) >>
  simp [CL_nestSeeds_FueledM_def, CL_nestSeeds_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def, COND_RATOR, bd4_option_apply, bd4_pair_apply, UNCURRY, LET_THM,
        CL_nestInstType_datF, bd4_nestContKey_eval, CL_nestPos_datF] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> REFL_TAC
QED

(* Lean: ConLeche.blockNestCtx_datF  Verify_BridgeDecl.lean:637 *)
Theorem CL_blockNestCtx_datF:
  !(p:CL_BlockShape) (findQ:CL_Name -> CL_ConstantInfo option) (FF:num).
    CL_blockNestCtx_FueledM p findQ FF = CL_blockNestCtx_CheckM p findQ
Proof
  simp [CL_blockNestCtx_FueledM_def, CL_blockNestCtx_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def, COND_RATOR, bd4_option_apply, bd4_pair_apply, UNCURRY, LET_THM,
        CL_unwrapOr_atF]
QED

(* Lean: ConLeche.classMinorSlot_datF  Verify_BridgeDecl.lean:646 *)
Theorem CL_classMinorSlot_datF:
  !(rd:CL_ClassRead) (c:num) (CC:CL_Name) (FF:num).
    CL_classMinorSlot_FueledM rd c CC FF = CL_classMinorSlot_CheckM rd c CC
Proof
  rpt gen_tac >> simp [CL_classMinorSlot_FueledM_def, CL_classMinorSlot_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def, COND_RATOR, bd4_option_apply, bd4_pair_apply, UNCURRY, LET_THM]
  >> rpt BasicProvers.TOP_CASE_TAC >> simp [CL_FueledM_pure_def, CL_FueledM_throw_def]
QED

(* Lean: ConLeche.classFieldsOf_datF  Verify_BridgeDecl.lean:652 *)
Theorem CL_classFieldsOf_datF:
  !(p:CL_BlockShape) (ctor:CL_Name) (ihs:(num # num) list) (FF:num) (i:num) (fs:CL_Expr list).
    CL_classFieldsOf_FueledM p ctor ihs i fs FF = CL_classFieldsOf_CheckM p ctor ihs i fs
Proof
  Induct_on `fs` >> rpt gen_tac >> simp [CL_classFieldsOf_FueledM_def, CL_classFieldsOf_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def, COND_RATOR, bd4_option_apply, bd4_pair_apply, UNCURRY, LET_THM,
        CL_Except_bind_simps]
  >> Cases_on `CL_Expr_nestOcc (CL_BlockShape_memberNames p) 0 0 (CL_Expr_fvarTypeD h)` >>
  rpt BasicProvers.TOP_CASE_TAC >> gvs [CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def, CL_Except_bind_simps, LET_THM]
QED

(* Lean: ConLeche.classNodesAgree_datF  Verify_BridgeDecl.lean:664 *)
Theorem CL_classNodesAgree_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (Mc:CL_TargetMajor) (tele:CL_Expr list) (leaf:CL_Expr) (fvs:CL_Expr list) (i:num) (ctor:CL_Name) (FF:num) (es:CL_NestCtorNf list).
    CL_classNodesAgree_FueledM (CL_fueledOpsM mode) env p formerTys Mc tele leaf fvs i ctor es FF =
      CL_classNodesAgree_CheckM (CL_fueledOps mode FF) env p formerTys Mc tele leaf fvs i ctor es
Proof
  Induct_on `es` >> simp [CL_classNodesAgree_FueledM_def, CL_classNodesAgree_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def, COND_RATOR, bd4_option_apply, bd4_pair_apply, UNCURRY, LET_THM,
        CL_targetK53_datF, CL_Except_bind_simps]
QED
