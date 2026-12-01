Theory CL3_Verify_Cached_IndRecC_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Cached_ExprOpsC CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_Name CLT3_Kernel_Inductives_FieldTele CLT3_Cached_IndRec
  CL_Kernel_ExprOps_1 CLT3_Cached_StateC CLT3_Kernel_Env CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_FEnv CLT3_Cached_CheckerC CLT_Kernel_ExprOps
  CLT3_Kernel_CheckerBase CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Env
  CLT3_Cached_IndPositivity CLT_Kernel_Level CLT3_Kernel_ExprOps CLT3_Kernel_Basis_Names CLT3_Cached_IndPass
  CLT3_Kernel_Level CLT3_Cached_CoreC CLT3_Kernel_Core CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Cached_IndWalksC_1 CL3_Verify_Cached_IndWalksC_2 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3
  CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7
  CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11
  CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15
  CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19
  CL3_Verify_Cached_OpsC_20 CL3_Verify_Cached_WalkersC_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_DeclCheck_1
  CL3_Verify_Cached_GuardsC_1 CL3_Verify_Cached_GuardsC_2 CL3_Verify_Cached_GuardsC_3
  CL3_Verify_Cached_GuardsC_4 CL3_Verify_Cached_GuardsC_5 CL3_Cached_CheckerC_1 CL3_Verify_Cached_IndRecC_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem class_fvarTypeD_agree[local]:
  !(e:CL_Expr).
    CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD e = CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD e
Proof
  Cases >> simp [CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def,
                 CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.Cached.classFieldsOfC_eq  Verify_Cached_IndRecC.lean:115 *)
Theorem CL_Cached_classFieldsOfC_eq:
  !(p:CL_BlockShape) (ctor:CL_Name) (ihs:(num # num) list) (i:num) (fs:CL_Expr list).
    CL_Cached_classFieldsOfC p ctor ihs i fs = CL_classFieldsOf_CheckCM p ctor ihs i fs
Proof
  rpt gen_tac >> qid_spec_tac `i` >> Induct_on `fs` >>
  simp [CL_Cached_classFieldsOfC_def, CL_classFieldsOf_CheckCM_def, CL_Expr_nestOccC_spec,
        class_fvarTypeD_agree]
QED

(* Lean: ConLeche.Cached.classNodesAgreeC_eq  Verify_Cached_IndRecC.lean:122 *)
Theorem CL_Cached_classNodesAgreeC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (formerTys:CL_Expr list) (Mc:CL_TargetMajor) (tele:CL_Expr list) (leaf:CL_Expr) (fvs:CL_Expr list) (i:num) (ctor:CL_Name) (E:CL_NestCtorNf list).
       CL_Cached_classNodesAgreeC mode fe p formerTys Mc tele leaf fvs i ctor E =
         CL_classNodesAgree_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env p formerTys Mc tele leaf fvs i
           ctor
           E)
Proof
  rpt strip_tac >> Induct_on `E` >>
  simp [CL_Cached_classNodesAgreeC_def, CL_classNodesAgree_CheckCM_def,
        CL_Expr_targetPiDomsWithC_eq, CL_Cached_targetK53C_eq]
QED

(* Lean: ConLeche.Cached.classFieldsAgreeC_eq  Verify_Cached_IndRecC.lean:133 *)
Theorem CL_Cached_classFieldsAgreeC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (formerTys:CL_Expr list) (Ms:CL_TargetMajor list) (fvs:CL_Expr list) (ctor:CL_Name) (E:CL_NestCtorNf list) (i:num) (ks:CL_ClassField list).
       CL_Cached_classFieldsAgreeC mode fe p formerTys Ms fvs ctor E i ks =
         CL_classFieldsAgree_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env p formerTys Ms fvs ctor E i ks)
Proof
  rpt strip_tac >> qid_spec_tac `i` >> Induct_on `ks` >>
  simp [CL_Cached_classFieldsAgreeC_def, CL_classFieldsAgree_CheckCM_def] >>
  Cases_on `h` >> simp [CL_Cached_classFieldsAgreeC_def, CL_classFieldsAgree_CheckCM_def,
                        CL_Cached_classNodesAgreeC_eq, class_fvarTypeD_agree]
QED

(* Lean: ConLeche.Cached.classCtorOfC_eq  Verify_Cached_IndRecC.lean:146 *)
Theorem CL_Cached_classCtorOfC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (formerTys:CL_Expr list) (rd:CL_ClassRead) (Ms:CL_TargetMajor list) (c:num) (ctor:CL_ConstantVal # num).
       CL_Cached_classCtorOfC mode fe p formerTys rd Ms c ctor =
         CL_classCtorOf_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env p formerTys rd Ms c ctor)
Proof
  rpt strip_tac >>
  simp [CL_Cached_classCtorOfC_def, CL_classCtorOf_CheckCM_def, CL_Cached_openPisAtFvarsC_eq,
        CL_Cached_classFieldsOfC_eq, CL_Cached_classFieldsAgreeC_eq, CL_Cached_targetCtorAtC_eq,
        CL_Expr_instPisWithC_eq]
QED

(* Lean: ConLeche.Cached.classCtorsOfC_eq  Verify_Cached_IndRecC.lean:153 *)
Theorem CL_Cached_classCtorsOfC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (formerTys:CL_Expr list) (rd:CL_ClassRead) (Ms:CL_TargetMajor list) (c:num) (cs:(CL_ConstantVal # num) list).
       CL_Cached_classCtorsOfC mode fe p formerTys rd Ms c cs =
         CL_classCtorsOf_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env p formerTys rd Ms c cs)
Proof
  rpt strip_tac >> Induct_on `cs` >>
  simp [CL_Cached_classCtorsOfC_def, CL_classCtorsOf_CheckCM_def, CL_Cached_classCtorOfC_eq]
QED

(* Lean: ConLeche.Cached.classesCtorsC_eq  Verify_Cached_IndRecC.lean:162 *)
Theorem CL_Cached_classesCtorsC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (formerTys:CL_Expr list) (rd:CL_ClassRead) (Ms:CL_TargetMajor list) (c:num) (rest:CL_TargetMajor list).
       CL_Cached_classesCtorsC mode fe p formerTys rd Ms c rest =
         CL_classesCtors_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env p formerTys rd Ms c rest)
Proof
  rpt strip_tac >> qid_spec_tac `c` >> Induct_on `rest` >>
  simp [CL_Cached_classesCtorsC_def, CL_classesCtors_CheckCM_def, CL_Cached_classCtorsOfC_eq]
QED

(* Lean: ConLeche.Cached.classesNfsC_eq  Verify_Cached_IndRecC.lean:171 *)
Theorem CL_Cached_classesNfsC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (formerTys:CL_Expr list) (tbl:CL_NestCtorNf list) (Ms:CL_TargetMajor list).
       CL_Cached_classesNfsC mode fe p formerTys tbl Ms =
         CL_classesNfs_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env p formerTys tbl Ms)
Proof
  rpt strip_tac >> Induct_on `Ms` >>
  simp [CL_Cached_classesNfsC_def, CL_classesNfs_CheckCM_def, CL_Cached_targetMajorNfsC_eq]
QED

(* Lean: ConLeche.Cached.classFormerTyC_eq  Verify_Cached_IndRecC.lean:179 *)
Theorem CL_Cached_classFormerTyC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(formers:CL_ConstantVal list).
       CL_Cached_classFormerTyC mode fe formers =
         CL_classFormerTy_CheckCM (CL_Cached_sharedOpsC mode fe) fe formers)
Proof
  rpt strip_tac >> simp [FUN_EQ_THM, CL_Cached_classFormerTyC_def, CL_classFormerTy_CheckCM_def,
                        CL_Cached_familyTelescopeC_eq, CL_Expr_instLevelParams_spec]
QED

(* Lean: ConLeche.Cached.unresolvedConstsErrorLC_true  Verify_Cached_IndRecC.lean:187 *)
Theorem CL_Cached_unresolvedConstsErrorLC_true:
  !(where_:CL_String) (e:CL_Expr).
    CL_Cached_unresolvedConstsErrorLC T where_ e = CL_unresolvedConstsError where_ e
Proof
  simp [CL_Cached_unresolvedConstsErrorLC_def, CL_unresolvedConstsError_def, CL_Expr_mentionsAnyConstC_spec]
QED

(* Lean: ConLeche.Cached.classConstOkC_eq  Verify_Cached_IndRecC.lean:192 *)
Theorem CL_Cached_classConstOkC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(cv:CL_ConstantVal).
       CL_Cached_classConstOkC mode fe cv = CL_classConstOk_CheckCM (CL_Cached_sharedOpsC mode fe) fe cv)
Proof
  rpt strip_tac >>
  simp [CL_Cached_classConstOkC_def, CL_classConstOk_CheckCM_def, CL_Cached_sharedOpsC_def,
        CL_Cached_opI_def, CL_Cached_opS_def, CL_Cached_constsResolveFC_spec,
        CL_Expr_allLevelParamsDefinedC_spec, CL_Cached_unresolvedConstsErrorLC_true]
QED

(* Lean: ConLeche.Cached.classRecTyCheckC_eq  Verify_Cached_IndRecC.lean:198 *)
Theorem CL_Cached_classRecTyCheckC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(cvRi:CL_ConstantVal) (cvG:CL_ConstantVal).
       CL_Cached_classRecTyCheckC mode fe cvRi cvG =
         CL_classRecTyCheck_CheckCM (CL_Cached_sharedOpsC mode fe) fe cvRi cvG)
Proof
  rpt strip_tac >>
  simp [CL_Cached_classRecTyCheckC_def, CL_classRecTyCheck_CheckCM_def, CL_Cached_classConstOkC_eq,
        CL_Cached_sharedOpsC_def, CL_Cached_opB_def]
QED

(* Lean: ConLeche.Cached.classRecTyOkC_eq  Verify_Cached_IndRecC.lean:203 *)
Theorem CL_Cached_classRecTyOkC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(g:CL_ClassGen) (k:num) (rc:CL_RecShape) (cvRi:CL_ConstantVal) (c:num).
       CL_Cached_classRecTyOkC mode fe g k rc cvRi c =
         CL_classRecTyOk_CheckCM (CL_Cached_sharedOpsC mode fe) fe g k rc cvRi c)
Proof
  rpt strip_tac >>
  simp [CL_Cached_classRecTyOkC_def, CL_classRecTyOk_CheckCM_def, CL_Cached_classGenRecTyC_eq,
        CL_Cached_classRecTyCheckC_eq]
QED

(* Lean: ConLeche.Cached.classRecTysOkC_eq  Verify_Cached_IndRecC.lean:208 *)
Theorem CL_Cached_classRecTysOkC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(g:CL_ClassGen) (k:num) (rcs:CL_RecShape list) (cvs:CL_ConstantVal list) (cs:num list).
       CL_Cached_classRecTysOkC mode fe g k rcs cvs cs =
         CL_classRecTysOk_CheckCM (CL_Cached_sharedOpsC mode fe) fe g k rcs cvs cs)
Proof
  rpt strip_tac >> qid_spec_tac `cs` >> qid_spec_tac `cvs` >> Induct_on `rcs` >>
  simp [CL_Cached_classRecTysOkC_def, CL_classRecTysOk_CheckCM_def] >>
  rpt gen_tac >> Cases_on `cvs` >> Cases_on `cs` >>
  simp [CL_Cached_classRecTysOkC_def, CL_classRecTysOk_CheckCM_def, CL_Cached_classRecTyOkC_eq]
QED

(* Lean: ConLeche.Cached.classRuleCheckC_eq  Verify_Cached_IndRecC.lean:217 *)
Theorem CL_Cached_classRuleCheckC_eq:
  !(mode:CL_CheckMode) (feT:CL_FEnv).
    CL_FEnv_ok feT ==>
    (!(feR:CL_FEnv).
       CL_FEnv_ok feR ==>
       (!(cvR:CL_ConstantVal) (n:num) (gen:CL_Expr).
          CL_Cached_classRuleCheckC mode feT feR cvR n gen =
            CL_classRuleCheck_CheckCM (CL_Cached_sharedOpsRuleR mode feR) feT feR cvR n gen))
Proof
  rpt strip_tac >>
  simp [CL_Cached_classRuleCheckC_def, CL_classRuleCheck_CheckCM_def, CL_Cached_constsResolveFC_spec,
        CL_Expr_allLevelParamsDefinedC_spec, CL_Cached_unresolvedConstsErrorLC_true,
        CL_Cached_sharedOpsRuleR_def, CL_Cached_sharedOpsC_def, CL_Cached_opI_def,
        CL_StateT_bind_assoc, CL_StateT_bind_pure]
QED
