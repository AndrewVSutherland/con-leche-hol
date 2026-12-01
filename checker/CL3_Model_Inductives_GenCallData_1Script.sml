Theory CL3_Model_Inductives_GenCallData_1
Ancestors
  CLT_Prelude list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT3_Kernel_Inductives_StructParts CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Expr CLT_Kernel_Name
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_CoreDefs CLT_Semantics_Interp CLT_Kernel_ExprOps CLT_SetTheory_Core
  CLT_Verify_Denote CL3_Kernel_Inductives_GenRec_1 CL3_Verify_Inductives_GenRecRun_1
  CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4
  CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7
  CL3_Verify_Inductives_GenRecRun_8 CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_GenRecAssembly_1
  CL3_Model_Inductives_GenRecAssembly_2 CL3_Model_Inductives_TargetRuleData_1
  CL3_Model_Inductives_GenNodeList_1 CL3_Model_Inductives_GenNodeList_2 CL3_Model_Inductives_GenNodeList_3
  CL3_Model_Inductives_GenNodeList_4 CL3_Model_Inductives_GenNodeList_5 CL3_Model_Inductives_GenNodeList_6
  CL3_Model_Inductives_GenRecStage_1 CL3_Model_Inductives_GenRecStage_2 CL3_Model_Inductives_GenRecStage_3
  CL3_Kernel_CheckerBase_1 CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4
  CL3_Model_Inductives_ClassRecKit_1 CL3_Model_Inductives_ClassRecKit_2 CL3_Model_Inductives_ClassRecKit_3
  CL3_Model_Inductives_ClassRecKit_4 CL3_Model_Inductives_ClassRecKit_5 CL3_Verify_Inductives_GenK53Rename_1
  CL3_Verify_Inductives_GenK53Rename_2 CL3_Verify_Inductives_GenK53Rename_3
  CL3_Verify_Inductives_GenK53Rename_4 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Verify_Inductives_ClassGenMinorSyn_1 CL3_SetModel_UnionRec_1
  CL3_Model_Inductives_GenCallKit_1 CL3_Model_Inductives_GenCallKit_2 CL3_Model_Inductives_GenCallKit_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem genCallData_bare_ok[local]:
  !xs p m fe. CL_FEnv_ok fe ==> CL_FEnv_ok (CL_consBlockRecsBareF p m xs fe)
Proof
  Induct >> simp [CL_consBlockRecsBareF_def, FORALL_PROD, CL_FEnv_ok_push]
QED

Theorem genCallData_rules[local]:
  !FF env p Ms cvGs rd g cv c xs rhss.
  CL_classRulesOk_CheckM (CL_fueledOps CL_CheckMode_verified FF) (CL_mkFEnv env)
    (CL_classFeR p Ms cvGs rd (CL_mkFEnv env)) g (CL_classRecOf rd cvGs) cv c xs = CL_Except_ok rhss ==>
  !j x. oEL j xs = SOME x ==> ?gen. CL_classGenRule g (CL_classRecOf rd cvGs)
      (MAP CL_Level_param cv.levelParams) c x = SOME gen
Proof
  rpt gen_tac >> disch_tac >>
  mp_tac (Q.SPECL [`CL_CheckMode_verified`, `CL_mkFEnv env`] CL_classRulesOk_run) >>
  simp [CL_FEnv_ok_mkFEnv] >>
  disch_then (qspec_then `CL_classFeR p Ms cvGs rd (CL_mkFEnv env)` mp_tac) >>
  impl_tac >- simp [CL_classFeR_def, genCallData_bare_ok, CL_FEnv_ok_mkFEnv] >>
  disch_then (drule_then (mp_tac o CONJUNCT2)) >> rpt strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >> qexists_tac `gen` >> first_assum ACCEPT_TAC
QED

Theorem genCallData_ctors[local]:
  CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST (R)) (FST (SND (R))) (FST (SND (SND (R)))) (FST (SND (SND (SND (R))))) (FST (SND (SND (SND (SND (R)))))) (FST (SND (SND (SND (SND (SND (R))))))) (FST (SND (SND (SND (SND (SND (SND (R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (R))))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) ==>
  CL_classesCtors_CheckM (CL_fueledOps CL_CheckMode_verified FF) envC p
    (MAP (\x:CL_ConstantVal. x.type) (CL_BlockShape_formers p)) (FST (SND (R)))
    (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) 0 (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) = CL_Except_ok (FST (SND (SND (SND (SND (SND (SND (SND (SND (R))))))))))
Proof
  simp [CL_GenRecRun_def, CL_mkFEnv_def, CL_FEnv_ofParts_def]
QED

(* Lean: ConLeche.Model.genCtor_at  Model_Inductives_GenCallData.lean:39 *)
Theorem CL_Model_genCtor_at:
  !(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST (R)) (FST (SND (R))) (FST (SND (SND (R)))) (FST (SND (SND (SND (R))))) (FST (SND (SND (SND (SND (R)))))) (FST (SND (SND (SND (SND (SND (R))))))) (FST (SND (SND (SND (SND (SND (SND (R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (R))))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) ==>
    !(c:num). c < LENGTH (CL_tgtRs out) ==>
    !(j:num). j < LENGTH (CL_Model_tgtMajor out c).ctors ==>
    (?(cls:num) (M0:CL_TargetMajor) (nfs:CL_NestCtorNf list) (ctor:CL_ConstantVal # num) (x:CL_ClassCtor) (gen:CL_Expr).
      oEL c (FST (SND (R))).recCls = SOME cls /\
      cls < LENGTH (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) /\
      oEL cls (FST (SND (SND (SND (SND (SND (R))))))) = SOME M0 /\
      oEL cls (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) = SOME (<| ind := M0.ind ; lvls := M0.lvls ; ds := M0.ds ; nPc := M0.nPc ; nIdx := M0.nIdx ; ctors := M0.ctors ; member := M0.member ; nfs := nfs ; pfvs := M0.pfvs |> : CL_TargetMajor) /\
      CL_Model_tgtMajor out c = (<| ind := M0.ind ; lvls := M0.lvls ; ds := M0.ds ; nPc := M0.nPc ; nIdx := M0.nIdx ; ctors := M0.ctors ; member := M0.member ; nfs := nfs ; pfvs := M0.pfvs |> : CL_TargetMajor) /\
      (?(x1:unit). CL_ClassMajorRun CL_CheckMode_verified FF (CL_mkFEnv envC) p (FST (SND (SND (R)))).params (CL_List_getD (FST (SND (SND (SND (SND (R)))))) cls CL_instInhabitedClassKey) M0 x1 /\ T) /\
      CL_targetMajorNfs_CheckM (CL_fueledOps CL_CheckMode_verified FF) envC p (MAP (\(x2:CL_ConstantVal). x2.type) (CL_BlockShape_formers p)) M0.pfvs M0.lvls M0.ds M0.ctors (FST (SND (SND (SND (SND (SND (SND (R)))))))).ctorNfs = CL_Except_ok nfs /\
      oEL j M0.ctors = SOME ctor /\
      oEL j (CL_List_getD (FST (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))) cls []) = SOME x /\
      CL_Model_genCtorAt (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) (FST (SND (R))) c j = x /\
      (?(x1:CL_NestCtorNf list # CL_NestCtorNf # num # (num # num) list # CL_Expr list # CL_Expr).
         CL_ClassCtorRun CL_CheckMode_verified FF envC p (MAP (\(x2:CL_ConstantVal). x2.type) (CL_BlockShape_formers p)) (FST (SND (R))) (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) cls ctor x (FST x1) (FST (SND x1)) (FST (SND (SND x1))) (FST (SND (SND (SND x1)))) (FST (SND (SND (SND (SND x1))))) (SND (SND (SND (SND (SND x1))))) /\ T) /\
      CL_classGenRule (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) (CL_classRecOf (FST (SND (R))).recCls (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R))))))))))))) (MAP CL_Level_param (FST (CL_List_getD out c (CL_instInhabitedConstantVal, (CL_instInhabitedTargetMajor, [])))).levelParams) cls x = SOME gen)
Proof
  rpt strip_tac >>
  `c < LENGTH out` by fs [CL_tgtRs_def] >>
  drule_then (qspec_then `c` mp_tac) CL_Model_genOut_cls >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `CL_Model_tgtMajor out c = (<| ind := M0.ind ; lvls := M0.lvls ; ds := M0.ds ; nPc := M0.nPc ; nIdx := M0.nIdx ; ctors := M0.ctors ; member := M0.member ; nfs := nfs ; pfvs := M0.pfvs |> : CL_TargetMajor)` by
    simp [CL_Model_tgtMajor_def, CL_List_getD_def, CL_Option_getD_def] >>
  drule_then (qspecl_then [`c`, `rc`] mp_tac) CL_Model_genRecRun_at >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> gvs [] >>
  drule_then strip_assume_tac genCallData_ctors >>
  drule_then strip_assume_tac CL_classesCtors_run >>
  first_x_assum (qspecl_then [`c'`, `(<| ind := M0.ind ; lvls := M0.lvls ; ds := M0.ds ; nPc := M0.nPc ; nIdx := M0.nIdx ; ctors := M0.ctors ; member := M0.member ; nfs := nfs ; pfvs := M0.pfvs |> : CL_TargetMajor)`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  drule_then strip_assume_tac CL_classCtorsOf_run >>
  `?ctor. oEL j M0.ctors = SOME ctor` by simp [oEL_THM] >>
  first_x_assum (qspecl_then [`j`, `ctor`] mp_tac) >> simp [] >> strip_tac >>
  rename1 `oEL j _ = SOME (xc:CL_ClassCtor)` >>
  drule_then strip_assume_tac genCallData_rules >>
  fs [CL_List_getD_def, CL_Option_getD_def] >>
  first_x_assum (qspecl_then [`j`, `xc`] mp_tac) >> simp [] >> strip_tac >>
  qexists_tac `gen` >>
  fs [CL_Model_genCtorAt_def, CL_Model_genClsOf_def, CL_GenRecRun_g_def,
    CL_genRecGen_def, CL_List_getD_def, CL_Option_getD_def] >>
  qexists_tac `x1` >> first_assum ACCEPT_TAC
QED

Theorem genCallData_rec_mem[local]:
  MEM (i,t,tele) (CL_ClassCtor_recs x) ==>
  i < x.nF /\ CL_List_getD x.kinds i CL_ClassField_ordinary = CL_ClassField_recursive t tele
Proof
  REWRITE_TAC [CL_ClassCtor_recs_def] >> MATCH_ACCEPT_TAC CL_ClassGen_recs_mem
QED

Theorem genCallData_ty_le[local]:
  !FF env g k recs cvs cls cvGs.
    CL_classRecTysOk_CheckM (CL_fueledOps CL_CheckMode_verified FF) (CL_mkFEnv env)
      g k recs cvs cls = CL_Except_ok cvGs ==> LENGTH cvGs <= LENGTH cls
Proof
  rpt gen_tac >> disch_tac >>
  mp_tac (Q.SPECL [`CL_CheckMode_verified`,`CL_mkFEnv env`] CL_classRecTysOk_run) >>
  simp [CL_FEnv_ok_mkFEnv] >> disch_then drule >> strip_tac >>
  CCONTR_TAC >> fs [NOT_LESS_EQUAL] >>
  first_x_assum (qspecl_then [`LENGTH (cls:num list)`, `EL (LENGTH (cls:num list)) recs`] mp_tac) >>
  simp [oEL_THM]
QED

Theorem genCallData_out_len[local]:
  !FF env p Ms cvGs cls g out.
    CL_classRecsRulesOk_CheckM (CL_fueledOps CL_CheckMode_verified FF) (CL_mkFEnv env)
      (CL_classFeR p Ms cvGs cls (CL_mkFEnv env)) g (CL_classRecOf cls cvGs) cvGs cls = CL_Except_ok out ==>
    LENGTH out = MIN (LENGTH cvGs) (LENGTH cls)
Proof
  rpt gen_tac >> disch_tac >>
  mp_tac (Q.SPECL [`CL_CheckMode_verified`,`CL_mkFEnv env`] CL_classRecsRulesOk_run) >>
  simp [CL_FEnv_ok_mkFEnv] >>
  disch_then (qspec_then `CL_classFeR p Ms cvGs cls (CL_mkFEnv env)` mp_tac) >>
  impl_tac >- simp [CL_classFeR_def, genCallData_bare_ok, CL_FEnv_ok_mkFEnv] >>
  disch_then drule >> simp []
QED

Theorem genCallData_lengths[local]:
  CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST (R)) (FST (SND (R))) (FST (SND (SND (R)))) (FST (SND (SND (SND (R))))) (FST (SND (SND (SND (SND (R)))))) (FST (SND (SND (SND (SND (SND (R))))))) (FST (SND (SND (SND (SND (SND (SND (R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (R))))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) ==>
  LENGTH (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) <= LENGTH (FST (SND R)).recCls /\ LENGTH out = LENGTH (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R))))))))))))
Proof
  simp [CL_GenRecRun_def] >> strip_tac >>
  drule_then assume_tac genCallData_ty_le >>
  drule_then SUBST1_TAC genCallData_out_len >> simp [MIN_EQ_LE]
QED

Theorem genCallData_ih_open[local]:
  CL_ClassGen_ihParts g t tele w d = SOME (xs,idx) ==>
  ?leaf. CL_openPisAtFvars tele w d = SOME (xs,leaf)
Proof
  Cases_on `CL_openPisAtFvars tele w d` >> simp [CL_ClassGen_ihParts_def] >>
  rename1 `CL_openPisAtFvars tele w d = SOME opened` >>
  Cases_on `opened` >> simp []
QED

(* Lean: ConLeche.Model.genCall_data  Model_Inductives_GenCallData.lean:90 *)
Theorem CL_Model_genCall_data:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    !(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST (R)) (FST (SND (R))) (FST (SND (SND (R)))) (FST (SND (SND (SND (R))))) (FST (SND (SND (SND (SND (R)))))) (FST (SND (SND (SND (SND (SND (R))))))) (FST (SND (SND (SND (SND (SND (SND (R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (R))))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) ==>
    !(c:num). c < LENGTH (CL_tgtRs out) ==>
    !(j:num). j < LENGTH (CL_Model_tgtMajor out c).ctors ==>
    !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) (tup:num -> 'V list -> 'V) (rho:num -> 'V) (xs:'V list) (fs:'V list) (v:'V).
      CL_Model_genCallT L tup rho (\(c':num) (j':num). CL_Model_genIhdAV acval envC (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) (FST (SND (R))) psi c' j') xs c j fs v ==>
      (?(cls:num) (M0:CL_TargetMajor) (nfs:CL_NestCtorNf list) (ctor:CL_ConstantVal # num) (x:CL_ClassCtor) (i:num) (tt:num) (tele:num) (fvsR:CL_Expr list) (oR:CL_Expr) (ws:CL_Expr list) (xsO:CL_Expr list) (leafO:CL_Expr) (bs:'V list).
      oEL c (FST (SND (R))).recCls = SOME cls /\
      cls < LENGTH (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) /\
      oEL cls (FST (SND (SND (SND (SND (SND (R))))))) = SOME M0 /\
      oEL cls (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) = SOME (<| ind := M0.ind ; lvls := M0.lvls ; ds := M0.ds ; nPc := M0.nPc ; nIdx := M0.nIdx ; ctors := M0.ctors ; member := M0.member ; nfs := nfs ; pfvs := M0.pfvs |> : CL_TargetMajor) /\
      CL_Model_tgtMajor out c = (<| ind := M0.ind ; lvls := M0.lvls ; ds := M0.ds ; nPc := M0.nPc ; nIdx := M0.nIdx ; ctors := M0.ctors ; member := M0.member ; nfs := nfs ; pfvs := M0.pfvs |> : CL_TargetMajor) /\
      (?(x1:unit). CL_ClassMajorRun CL_CheckMode_verified FF (CL_mkFEnv envC) p (FST (SND (SND (R)))).params (CL_List_getD (FST (SND (SND (SND (SND (R)))))) cls CL_instInhabitedClassKey) M0 x1 /\ T) /\
      CL_targetMajorNfs_CheckM (CL_fueledOps CL_CheckMode_verified FF) envC p (MAP (\(x2:CL_ConstantVal). x2.type) (CL_BlockShape_formers p)) M0.pfvs M0.lvls M0.ds M0.ctors (FST (SND (SND (SND (SND (SND (SND (R)))))))).ctorNfs = CL_Except_ok nfs /\
      oEL j M0.ctors = SOME ctor /\
      oEL j (CL_List_getD (FST (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))) cls []) = SOME x /\
         (?(x1:CL_NestCtorNf list # CL_NestCtorNf # num # (num # num) list # CL_Expr list # CL_Expr).
         CL_ClassCtorRun CL_CheckMode_verified FF envC p (MAP (\(x2:CL_ConstantVal). x2.type) (CL_BlockShape_formers p)) (FST (SND (R))) (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) cls ctor x (FST x1) (FST (SND x1)) (FST (SND (SND x1))) (FST (SND (SND (SND x1)))) (FST (SND (SND (SND (SND x1))))) (SND (SND (SND (SND (SND x1))))) /\ T) /\
         i < x.nF /\
         CL_List_getD x.kinds i CL_ClassField_ordinary = CL_ClassField_recursive tt tele /\
         CL_openPisAtFvars x.nF x.tyD (LENGTH (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R))))))))))))) = SOME (fvsR, oR) /\
         CL_targetPiDomsWith fvsR x.tyN = SOME ws /\
         CL_openPisAtFvars tele (CL_List_getD ws i CL_instInhabitedExpr) (LENGTH (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) + x.nF) = SOME (xsO, leafO) /\
         oEL (CL_Model_genRecIdx (FST (SND (R))) tt) (FST (SND (R))).recCls = SOME tt /\
         CL_Model_genRecIdx (FST (SND (R))) tt < LENGTH (CL_tgtRs out) /\
         CL_Semantics_SpineFit L (CL_Semantics_consList (xs ++ fs) rho) (CL_Model_readOpenedDoms acval envC psi (LENGTH (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) + x.nF) xsO) bs /\
         v =
           CL_SetTheory_tagged L (CL_Model_genRecIdx (FST (SND (R))) tt)
             (tup (CL_Model_genRecIdx (FST (SND (R))) tt)
                (MAP (\(e:CL_Expr). CL_Semantics_interp L (CL_Semantics_consList bs (CL_Semantics_consList (xs ++ fs) rho)) (CL_Option_getD (CL_Verify_denote acval envC psi (LENGTH (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) + x.nF + LENGTH xsO) e) CL_Term_instInhabitedTerm))
                   (DROP (CL_List_getD (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) tt CL_instInhabitedTargetMajor).nPc (CL_Expr_getAppArgs leafO))))
             (CL_Semantics_interp L (CL_Semantics_consList bs (CL_Semantics_consList (xs ++ fs) rho)) (CL_Option_getD (CL_Verify_denote acval envC psi (LENGTH (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) + x.nF + LENGTH xsO) (CL_Expr_mkAppN (CL_List_getD fvsR i CL_instInhabitedExpr) xsO)) CL_Term_instInhabitedTerm)))
Proof
  rpt strip_tac >>
  drule_then (qspecl_then [`c`, `j`] mp_tac) CL_Model_genCtor_at >>
  impl_tac >- simp [] >> strip_tac >>
  qpat_x_assum `CL_Model_genCallT _ _ _ _ _ _ _ _ _` mp_tac >>
  simp [CL_Model_genCallT_def, CL_Model_genIhdAV_def, MEM_MAP] >> strip_tac >>
  rename1 `MEM rec (CL_ClassCtor_recs x)` >> PairCases_on `rec` >>
  fs [] >>
  drule_then strip_assume_tac genCallData_rec_mem >>
  drule_then (qspecl_then [`rec0`,`rec1`,`rec2`] mp_tac) CL_classGenRule_ih >>
  simp [] >> strip_tac >>
  fs [CL_GenRecRun_g_def, CL_genRecGen_def] >>
  drule_then strip_assume_tac genCallData_ih_open >> gvs [] >>
  drule_then strip_assume_tac genCallData_lengths >>
  drule_then drule CL_Model_genRecIdx_spec >> strip_tac >>
  qexistsl_tac [`rec0`, `rec1`, `rec2`, `xsO`, `leaf`, `bs`] >>
  fs [CL_Option_getD_def, MAP_MAP_o, combinTheory.o_DEF, CL_tgtRs_def] >>
  gvs [CL_ClassGen_ihParts_def] >>
  qexists_tac `x1'` >> first_assum ACCEPT_TAC
QED
