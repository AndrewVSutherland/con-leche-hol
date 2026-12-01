Theory CL3_Verify_Inductives_GenRecRun_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Level CLT3_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_Name
  CLT3_Kernel_FEnv CLT_Kernel_ExprOps CLT3_Kernel_CheckerBase CLT_Kernel_Level CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_ExceptBind_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_TypeChecker_1 CL3_Kernel_DeclCheck_1
  CL3_Verify_EnvBound_1 CL3_Verify_CheckerF_1 CL3_Verify_CheckerF_2 CL3_Verify_CheckerF_3 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_Inductives_BlockRecRun_1 CL3_Verify_Inductives_BlockRecRun_2
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.classesCtors_run  Verify_Inductives_GenRecRun.lean:368 *)
Theorem CL_classesCtors_run:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (rd:CL_ClassRead) (Ms:CL_TargetMajor list) (FF:num) (c0:num) (Ms':CL_TargetMajor list) (xss:CL_ClassCtor list list).
    CL_classesCtors_CheckM (CL_fueledOps mode FF) env p formerTys rd Ms c0 Ms' = CL_Except_ok xss ==>
    LENGTH xss = LENGTH Ms' /\
    (!(i:num) (M:CL_TargetMajor).
       oEL i Ms' = SOME M ==>
       (?(xs:CL_ClassCtor list).
          oEL i xss = SOME xs /\
          CL_classCtorsOf_CheckM (CL_fueledOps mode FF) env p formerTys rd Ms (c0 + i) M.ctors =
            CL_Except_ok xs))
Proof
  ntac 9 gen_tac >> MAP_EVERY qid_spec_tac [`c0`, `Ms'`] >> Induct
  >- simp [CL_classesCtors_CheckM_def, oEL_def]
  >> rpt gen_tac >>
  simp [Once CL_classesCtors_CheckM_def, CL_Except_bind_ok] >>
  strip_tac >> gvs [] >>
  first_x_assum (drule_then strip_assume_tac) >>
  simp [] >> rpt gen_tac >> Cases_on `i` >> simp [oEL_def] >>
  strip_tac >> gvs [] >>
  gvs [GSYM ADD1, ADD_CLAUSES] >> metis_tac []
QED

Theorem classConstOk_guards:
  !mode env (cv:CL_ConstantVal) FF.
    CL_classConstOk_CheckM (CL_fueledOps mode FF) (CL_mkFEnv env) cv = CL_Except_ok () ==>
    CL_litShapeOk (CL_ConstantInfo_axiomInfo cv) /\
    CL_Env_findQ env cv.name = NONE /\
    CL_Name_nodup cv.levelParams /\
    CL_Expr_looseBVarsBounded 0 cv.type /\
    ~CL_Expr_hasFvar cv.type /\
    CL_Expr_allLevelParamsDefined cv.levelParams cv.type /\
    CL_Expr_constsResolve env cv.type /\
    ?stype u.
      CL_inferTypeCore mode F env FF 0 cv.type = CL_Except_ok stype /\
      CL_ensureSortCore mode F env FF 0 stype = CL_Except_ok u
Proof
  rpt gen_tac >>
  simp [CL_classConstOk_CheckM_def, CL_Except_bind_simps, CL_mkFEnv_findQ,
        CL_constsResolveF_eq, CL_mkFEnv_env, CL_fueledOps_def] >>
  Cases_on `CL_Env_findQ env cv.name` >> simp [] >>
  Cases_on `CL_litShapeOk (CL_ConstantInfo_axiomInfo cv)` >> simp [] >>
  Cases_on `CL_Name_nodup cv.levelParams` >> simp [] >>
  Cases_on `CL_Expr_looseBVarsBounded 0 cv.type` >> simp [] >>
  Cases_on `CL_Expr_hasFvar cv.type` >> simp [] >>
  Cases_on `CL_Expr_allLevelParamsDefined cv.levelParams cv.type` >> simp [] >>
  Cases_on `CL_Expr_constsResolve env cv.type` >> simp [CL_Except_bind_ok] >> metis_tac []
QED

(* Lean: ConLeche.classConstOk_inv  Verify_Inductives_GenRecRun.lean:400 *)
Theorem CL_classConstOk_inv:
  !(mode:CL_CheckMode) (env:CL_Env) (cv:CL_ConstantVal) (FF:num).
    CL_classConstOk_CheckM (CL_fueledOps mode FF) (CL_mkFEnv env) cv = CL_Except_ok () ==>
    CL_Env_findQ env cv.name = NONE /\
    CL_Name_nodup cv.levelParams /\
    CL_Expr_looseBVarsBounded 0 cv.type /\
    ~CL_Expr_hasFvar cv.type /\
    CL_Expr_allLevelParamsDefined cv.levelParams cv.type /\
    CL_Expr_constsResolve env cv.type /\
    (?(stype:CL_Expr) (u:CL_Level).
       CL_inferTypeCore mode F env FF 0 cv.type = CL_Except_ok stype /\
       CL_ensureSortCore mode F env FF 0 stype = CL_Except_ok u)
Proof
  metis_tac [classConstOk_guards]
QED

(* Lean: ConLeche.classConstOk_typeWF  Verify_Inductives_GenRecRun.lean:442 *)
Theorem CL_classConstOk_typeWF:
  !(mode:CL_CheckMode) (env:CL_Env) (cv:CL_ConstantVal) (FF:num).
    CL_classConstOk_CheckM (CL_fueledOps mode FF) (CL_mkFEnv env) cv = CL_Except_ok () ==>
    ~CL_Expr_hasFvar cv.type /\
    CL_Expr_allLevelParamsDefined cv.levelParams cv.type /\
    CL_Expr_constsResolve env cv.type /\
    CL_Expr_looseBVarsBounded 0 cv.type
Proof
  metis_tac [CL_classConstOk_inv]
QED

(* Lean: ConLeche.classConstOk_litShapeAt  Verify_Inductives_GenRecRun.lean:453 *)
Theorem CL_classConstOk_litShapeAt:
  !(mode:CL_CheckMode) (env:CL_Env) (cv:CL_ConstantVal) (FF:num).
    CL_classConstOk_CheckM (CL_fueledOps mode FF) (CL_mkFEnv env) cv = CL_Except_ok () ==> CL_LitShapeAt cv
Proof
  metis_tac [classConstOk_guards, CL_litShapeAt_of_check]
QED

(* Lean: ConLeche.classConstOk_checked  Verify_Inductives_GenRecRun.lean:468 *)
Theorem CL_classConstOk_checked:
  !(mode:CL_CheckMode) (env:CL_Env) (cv:CL_ConstantVal) (FF:num).
    CL_classConstOk_CheckM (CL_fueledOps mode FF) (CL_mkFEnv env) cv = CL_Except_ok () ==>
    CL_ConstChecked mode FF env cv cv
Proof
  simp [CL_ConstChecked_def] >> metis_tac [CL_classConstOk_inv]
QED

(* Lean: ConLeche.ClassRecTyRun  Verify_Inductives_GenRecRun.lean:480 *)
Definition CL_ClassRecTyRun_def:
  CL_ClassRecTyRun (mode:CL_CheckMode) (FF:num) (fe:CL_FEnv) (g:CL_ClassGen) (k:num) (rc:CL_RecShape)
    (c:num)
    (cvG:CL_ConstantVal)
    (gty:CL_Expr) <=>
    rc.tgt = CL_Option_getD (CL_List_getD g.cls c CL_instInhabitedTargetMajor).member k /\
    rc.rP = g.nP + LENGTH g.slots /\
    rc.mI = rc.rP + (CL_List_getD g.cls c CL_instInhabitedTargetMajor).nIdx /\
    CL_classGenRecTy g c = SOME gty /\
    cvG =
      (let xsrc = rc.cvR in
       (<| name := xsrc.name ; levelParams := xsrc.levelParams ; type := gty |> : CL_ConstantVal)) /\
    CL_classConstOk_CheckM (CL_fueledOps mode FF) fe cvG = CL_Except_ok ()
End

(* Lean: ConLeche.ClassRecTyRun.type_eq  Verify_Inductives_GenRecRun.lean:496 *)
Theorem CL_ClassRecTyRun_type_eq:
  !(mode:CL_CheckMode) (FF:num) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(g:CL_ClassGen) (k:num) (rc:CL_RecShape) (c:num) (cvG:CL_ConstantVal) (TT:CL_Expr).
       CL_ClassRecTyRun mode FF fe g k rc c cvG TT ==> cvG.type = TT)
Proof
  rw [CL_ClassRecTyRun_def] >> simp []
QED

(* Lean: ConLeche.classRecTyOk_run  Verify_Inductives_GenRecRun.lean:502 *)
Theorem CL_classRecTyOk_run:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(g:CL_ClassGen) (k:num) (rc:CL_RecShape) (cvRi:CL_ConstantVal) (c:num) (cvG:CL_ConstantVal) (FF:num).
       CL_classRecTyOk_CheckM (CL_fueledOps mode FF) fe g k rc cvRi c = CL_Except_ok cvG ==>
       (?(x:CL_Expr). CL_ClassRecTyRun mode FF fe g k rc c cvG x /\ T))
Proof
  rpt strip_tac >>
  fs [CL_classRecTyOk_CheckM_def, CL_Except_bind_simps] >>
  Cases_on `rc.tgt = CL_Option_getD (CL_List_getD g.cls c CL_instInhabitedTargetMajor).member k` >>
  fs [] >>
  Cases_on `rc.rP = g.nP + LENGTH g.slots /\
            rc.mI = rc.rP + (CL_List_getD g.cls c CL_instInhabitedTargetMajor).nIdx` >>
  fs [] >>
  Cases_on `CL_classGenRecTy g c` >>
  gvs [CL_unwrapOr_CheckM_def, CL_Except_bind_simps, CL_Except_bind_ok] >>
  gvs [CL_classRecTyCheck_CheckM_def, CL_Except_bind_ok] >>
  gvs [CL_ClassRecTyRun_def] >> metis_tac []
QED

(* Lean: ConLeche.classRecTysOk_run  Verify_Inductives_GenRecRun.lean:530 *)
Theorem CL_classRecTysOk_run:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(g:CL_ClassGen) (k:num) (FF:num) (recs:CL_RecShape list) (cvs:CL_ConstantVal list) (cls:num list) (cvGs:CL_ConstantVal list).
       CL_classRecTysOk_CheckM (CL_fueledOps mode FF) fe g k recs cvs cls = CL_Except_ok cvGs ==>
       LENGTH cvGs = LENGTH recs /\
       (!(i:num) (rc:CL_RecShape).
          oEL i recs = SOME rc ==>
          (?(c:num) (cvG:CL_ConstantVal).
             oEL i cls = SOME c /\
             oEL i cvGs = SOME cvG /\
             (?(x:CL_Expr). CL_ClassRecTyRun mode FF fe g k rc c cvG x /\ T))))
Proof
  ntac 2 gen_tac >> disch_tac >> ntac 3 gen_tac >> Induct
  >- simp [CL_classRecTysOk_CheckM_def, oEL_def]
  >> gen_tac >> Cases_on `cvs` >> Cases_on `cls` >>
  simp [Once CL_classRecTysOk_CheckM_def, CL_Except_bind_ok] >>
  rpt gen_tac >> strip_tac >> gvs [] >>
  first_x_assum (drule_then strip_assume_tac) >>
  simp [] >> rpt gen_tac >> Cases_on `i` >> simp [oEL_def] >>
  strip_tac >> gvs [] >>
  metis_tac [CL_classRecTyOk_run]
QED

(* Lean: ConLeche.ClassRuleRun  Verify_Inductives_GenRecRun.lean:563 *)
Definition CL_ClassRuleRun_def:
  CL_ClassRuleRun (mode:CL_CheckMode) (FF:num) (feT:CL_FEnv) (feR:CL_FEnv) (cvR:CL_ConstantVal) (n:num)
    (gen:CL_Expr)
    (out:CL_Expr)
    (rbs:CL_Expr list)
    (body:CL_Expr)
    (tyR:CL_Expr) <=>
    CL_Expr_looseBVarsBounded 0 gen /\
    ~CL_Expr_hasFvar gen /\
    out = gen /\
    CL_Expr_allLevelParamsDefined cvR.levelParams out /\
    CL_Expr_constsResolveF feR out /\
    (CL_fueledOps mode FF).inferType feR.env 0 out = CL_Except_ok tyR /\
    CL_Expr_stripLams n out = SOME (rbs, body) /\
    (!(b:CL_Expr). MEM b rbs ==> CL_Expr_constsResolveF feT b)
End
