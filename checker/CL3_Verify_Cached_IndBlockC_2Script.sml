Theory CL3_Verify_Cached_IndBlockC_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_ExprOpsC CLT_Kernel_Expr CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Name
  CLT3_Kernel_Inductives_FieldTele CLT_Kernel_ExprOps CL_Kernel_ExprOps_1 CLT3_Cached_IndBlock CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Error CLT3_Cached_IndRec CLT3_Kernel_ExprOps CLT3_Cached_StateC
  CLT3_Cached_IndPositivity CLT3_Kernel_Env CLT_Kernel_Level CLT3_Kernel_FEnv CLT3_Cached_CheckerC
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Basis_Names CLT3_Kernel_Core
  CLT3_Kernel_CheckerBase CLT3_Cached_CoreC CLT3_Kernel_Inductives_GenRec CL3_Verify_Cached_IndWalksC_1
  CL3_Verify_Cached_IndWalksC_2 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3
  CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7
  CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11
  CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15
  CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19
  CL3_Verify_Cached_OpsC_20 CL3_Kernel_Inductives_ClassRead_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Cached_IndRecC_1 CL3_Verify_Cached_IndRecC_2 CL3_Verify_Cached_IndRecC_3
  CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Cached_WalkersC_1
  CL3_Verify_Cached_IndPositivityC_1 CL3_Verify_Cached_IndPositivityC_2 CL3_Verify_Cached_IndPositivityC_3
  CL3_Verify_Cached_IndBlockC_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* The T2 and T3 definitions of fvarTypeD have identical clauses. *)
Theorem fvarTypeD_agrees[local]:
  !e. CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD e = CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD e
Proof
  Cases >> simp [CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def,
                 CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.Cached.classReadMinorC_eq  Verify_Cached_IndBlockC.lean:165 *)
Theorem CL_Cached_classReadMinorC_eq:
  !(nP:num) (motPos:num list) (d:num) (dom:CL_Expr).
    CL_Cached_classReadMinorC nP motPos d dom = CL_classReadMinor nP motPos d dom
Proof
  simp [CL_Cached_classReadMinorC_def, CL_classReadMinor_def,
        CL_Cached_openPisAtFvarsC_eq, CL_Expr_getAppArgsC_spec, fvarTypeD_agrees]
QED

(* Lean: ConLeche.Cached.classReadSlotsC_eq  Verify_Cached_IndBlockC.lean:170 *)
Theorem CL_Cached_classReadSlotsC_eq:
  !(nPc:CL_Name -> num) (np:num) (n:num) (motPos:num list) (d:num) (e:CL_Expr).
    CL_Cached_classReadSlotsC nPc np n motPos d e = CL_classReadSlots nPc np n motPos d e
Proof
  gen_tac >> gen_tac >> Induct >>
  simp [CL_Cached_classReadSlotsC_def, CL_classReadSlots_def] >>
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_Cached_classReadSlotsC_def, CL_classReadSlots_def,
        CL_Cached_classReadMinorC_eq, CL_Expr_getAppArgsC_spec,
        CL_Expr_instantiate1C_spec]
QED

(* Lean: ConLeche.Cached.classReadC_eq  Verify_Cached_IndBlockC.lean:180 *)
Theorem CL_Cached_classReadC_eq:
  !(nP:num) (nPc:CL_Name -> num) (recs:CL_RecShape list).
    CL_Cached_classReadC nP nPc recs = CL_classRead nP nPc recs
Proof
  simp [CL_Cached_classReadC_def, CL_classRead_def,
        CL_Cached_openPisAtFvarsC_eq, CL_Cached_classReadSlotsC_eq]
QED

(* Lean: ConLeche.Cached.classKeyOfC_eq  Verify_Cached_IndBlockC.lean:186 *)
Theorem CL_Cached_classKeyOfC_eq:
  !(nP:num) (params:CL_Expr list). CL_Cached_classKeyOfC nP params = CL_classKeyOf_CheckCM nP params
Proof
  rpt gen_tac >>
  `CL_Cached_targetCanonParamsC params = CL_targetCanonParams params` by
    simp [FUN_EQ_THM, CL_Cached_targetCanonParamsC_eq] >>
  simp [FUN_EQ_THM, CL_Cached_classKeyOfC_def, CL_classKeyOf_CheckCM_def,
        CL_Cached_classKeyCanonC_def, CL_classKeyCanon_def]
QED

(* Lean: ConLeche.Cached.targetOutsideInstC_eq  Verify_Cached_IndBlockC.lean:193 *)
Theorem CL_Cached_targetOutsideInstC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(II:CL_Name) (us:CL_Level list) (ds:CL_Expr list).
       CL_Cached_targetOutsideInstC mode fe II us ds =
         CL_targetOutsideInst_CheckCM (CL_Cached_sharedOpsC mode fe) fe II us ds)
Proof
  rpt gen_tac >> strip_tac >>
  simp [CL_Cached_targetOutsideInstC_def, CL_targetOutsideInst_CheckCM_def,
        CL_Cached_familyTelescopeC_eq, CL_Expr_instPisWithC_eq, CL_Expr_instLevelParams_spec]
QED

(* Lean: ConLeche.Cached.targetMajorOfC_eq  Verify_Cached_IndBlockC.lean:199 *)
Theorem CL_Cached_targetMajorOfC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (pfvs:CL_Expr list) (fvs:CL_Expr list) (mty:CL_Expr).
       CL_Cached_targetMajorOfC mode fe p pfvs fvs mty =
         CL_targetMajorOf_CheckCM (CL_Cached_sharedOpsC mode fe) fe p pfvs fvs mty)
Proof
  rpt gen_tac >> strip_tac >>
  simp [CL_Cached_targetMajorOfC_def, CL_targetMajorOf_CheckCM_def,
        CL_Expr_getAppArgsC_spec, CL_Expr_nestOccC_spec, CL_Cached_targetOutsideInstC_eq]
QED

(* Lean: ConLeche.Cached.targetPinTysC_eq  Verify_Cached_IndBlockC.lean:205 *)
Theorem CL_Cached_targetPinTysC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(d:num) (xs:CL_Expr list).
       CL_Cached_targetPinTysC mode fe d xs =
         CL_targetPinTys_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env d xs)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct >>
  simp [CL_Cached_targetPinTysC_def, CL_targetPinTys_CheckCM_def,
        CL_Cached_sharedOpsC_def, CL_Cached_opI_def]
QED

(* Lean: ConLeche.Cached.targetMajorPinsC_eq  Verify_Cached_IndBlockC.lean:212 *)
Theorem CL_Cached_targetMajorPinsC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rP:num) (M:CL_TargetMajor).
       CL_Cached_targetMajorPinsC mode fe rP M =
         CL_targetMajorPins_CheckCM (CL_Cached_sharedOpsC mode fe) fe rP M)
Proof
  rpt gen_tac >> strip_tac >>
  simp [CL_Cached_targetMajorPinsC_def, CL_targetMajorPins_CheckCM_def,
        CL_Cached_targetPinTysC_eq, CL_Cached_familyKeyCheckC_eq]
QED

(* Lean: ConLeche.Cached.classMajorsC_eq  Verify_Cached_IndBlockC.lean:216 *)
Theorem CL_Cached_classMajorsC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (pfvs:CL_Expr list) (keys:CL_ClassKey list).
       CL_Cached_classMajorsC mode fe p pfvs keys =
         CL_classMajors_CheckCM (CL_Cached_sharedOpsC mode fe) fe p pfvs keys)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> gen_tac >> Induct >>
  simp [CL_Cached_classMajorsC_def, CL_classMajors_CheckCM_def,
        CL_Cached_targetMajorOfC_eq, CL_Cached_targetMajorPinsC_eq]
QED

(* Lean: ConLeche.Cached.checkBlockClassesC_eq  Verify_Cached_IndBlockC.lean:223 *)
Theorem CL_Cached_checkBlockClassesC_eq:
  !(mode:CL_CheckMode) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(p:CL_BlockShape) (params:CL_Expr list).
       CL_Cached_checkBlockClassesC mode fe1 p params =
         CL_checkBlockClasses_CheckCM (CL_Cached_sharedOpsC mode fe1) fe1 p params)
Proof
  rpt gen_tac >> strip_tac >>
  simp [CL_Cached_checkBlockClassesC_def, CL_checkBlockClasses_CheckCM_def,
        CL_Cached_classReadC_eq, CL_Cached_classKeyOfC_eq, CL_Cached_classMajorsC_eq]
QED
