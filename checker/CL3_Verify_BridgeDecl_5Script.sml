Theory CL3_Verify_BridgeDecl_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Name CLT_Kernel_Name
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Env CLT3_Kernel_Inductives_Positivity CLT_Kernel_ExprOps
  CLT_Kernel_Env CL_Kernel_ExprOps_1 CLT3_Kernel_CheckerBase CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_FEnv CLT_Kernel_Level CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3
  CL3_Verify_BridgeDecl_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem apply_cond_datF[local]:
  (if b then f else g) x = if b then f x else g x
Proof
  Cases_on `b` >> simp []
QED

Theorem uncurry_projections_datF[local]:
  UNCURRY f p = f (FST p) (SND p)
Proof
  Cases_on `p` >> simp []
QED

(* Lean: ConLeche.classFieldsAgree_datF  Verify_BridgeDecl.lean:678 *)
Theorem CL_classFieldsAgree_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (Ms:CL_TargetMajor list) (fvs:CL_Expr list) (ctor:CL_Name) (E:CL_NestCtorNf list) (FF:num) (i:num) (ks:CL_ClassField list).
    CL_classFieldsAgree_FueledM (CL_fueledOpsM mode) env p formerTys Ms fvs ctor E i ks FF =
      CL_classFieldsAgree_CheckM (CL_fueledOps mode FF) env p formerTys Ms fvs ctor E i ks
Proof
  rpt gen_tac >> qid_spec_tac `i` >> Induct_on `ks`
  >- simp [CL_classFieldsAgree_FueledM_def, CL_classFieldsAgree_CheckM_def,
           CL_FueledM_pure_def]
  >> Cases_on `h` >>
  simp [CL_classFieldsAgree_FueledM_def, CL_classFieldsAgree_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_throw_def, apply_cond_datF,
        CL_unwrapOr_atF, CL_classNodesAgree_datF, uncurry_projections_datF]
QED

(* Lean: ConLeche.classCtorOf_datF  Verify_BridgeDecl.lean:693 *)
Theorem CL_classCtorOf_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (rd:CL_ClassRead) (Ms:CL_TargetMajor list) (c:num) (ctor:CL_ConstantVal # num) (FF:num).
    CL_classCtorOf_FueledM (CL_fueledOpsM mode) env p formerTys rd Ms c ctor FF =
      CL_classCtorOf_CheckM (CL_fueledOps mode FF) env p formerTys rd Ms c ctor
Proof
  simp [CL_classCtorOf_FueledM_def, CL_classCtorOf_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_unwrapOr_atF,
        CL_classMinorSlot_datF, CL_classFieldsOf_datF, CL_classFieldsAgree_datF,
        uncurry_projections_datF]
QED

(* Lean: ConLeche.classCtorsOf_datF  Verify_BridgeDecl.lean:701 *)
Theorem CL_classCtorsOf_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (rd:CL_ClassRead) (Ms:CL_TargetMajor list) (c:num) (FF:num) (cs:(CL_ConstantVal # num) list).
    CL_classCtorsOf_FueledM (CL_fueledOpsM mode) env p formerTys rd Ms c cs FF =
      CL_classCtorsOf_CheckM (CL_fueledOps mode FF) env p formerTys rd Ms c cs
Proof
  rpt gen_tac >> Induct_on `cs` >>
  simp [CL_classCtorsOf_FueledM_def, CL_classCtorsOf_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_classCtorOf_datF]
QED

(* Lean: ConLeche.classesCtors_datF  Verify_BridgeDecl.lean:712 *)
Theorem CL_classesCtors_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (rd:CL_ClassRead) (Ms:CL_TargetMajor list) (FF:num) (c:num) (l:CL_TargetMajor list).
    CL_classesCtors_FueledM (CL_fueledOpsM mode) env p formerTys rd Ms c l FF =
      CL_classesCtors_CheckM (CL_fueledOps mode FF) env p formerTys rd Ms c l
Proof
  rpt gen_tac >> qid_spec_tac `c` >> Induct_on `l` >>
  simp [CL_classesCtors_FueledM_def, CL_classesCtors_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_classCtorsOf_datF]
QED

(* Lean: ConLeche.classMajors_datF  Verify_BridgeDecl.lean:723 *)
Theorem CL_classMajors_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (pfvs:CL_Expr list) (FF:num) (keys:CL_ClassKey list).
       CL_classMajors_FueledM (CL_fueledOpsM mode) fe p pfvs keys FF =
         CL_classMajors_CheckM (CL_fueledOps mode FF) fe p pfvs keys)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> Induct_on `keys` >>
  simp [CL_classMajors_FueledM_def, CL_classMajors_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def,
        CL_targetMajorOf_datF, CL_targetMajorPins_datF]
QED

(* Lean: ConLeche.classesNfs_datF  Verify_BridgeDecl.lean:733 *)
Theorem CL_classesNfs_datF:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (tbl:CL_NestCtorNf list) (FF:num) (Ms:CL_TargetMajor list).
    CL_classesNfs_FueledM (CL_fueledOpsM mode) env p formerTys tbl Ms FF =
      CL_classesNfs_CheckM (CL_fueledOps mode FF) env p formerTys tbl Ms
Proof
  rpt gen_tac >> Induct_on `Ms` >>
  simp [CL_classesNfs_FueledM_def, CL_classesNfs_CheckM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_targetMajorNfs_datF]
QED

(* Lean: ConLeche.classFormerTy_datF  Verify_BridgeDecl.lean:744 *)
Theorem CL_classFormerTy_datF:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(formers:CL_ConstantVal list) (M:CL_TargetMajor) (FF:num).
       CL_classFormerTy_FueledM (CL_fueledOpsM mode) fe formers M FF =
         CL_classFormerTy_CheckM (CL_fueledOps mode FF) fe formers M)
Proof
  rpt strip_tac >>
  Cases_on `M.member` >>
  simp [CL_classFormerTy_FueledM_def, CL_classFormerTy_CheckM_def,
        CL_FueledM_pure_def] >>
  Cases_on `CL_FEnv_findQ fe M.ind` >> simp [CL_FueledM_throw_def] >>
  Cases_on `x` >>
  simp [CL_FueledM_bind_def, CL_FueledM_pure_def, CL_FueledM_throw_def,
        CL_familyTelescope_datF]
QED
