Theory CL3_Verify_Cached_GenRecC_27
Ancestors
  CLT3_Prelude list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_FEnv CLT3_Kernel_Error CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Env CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Verify_EnvWF CLT_Kernel_Level
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2
  CL3_Verify_Inductives_RecStage_3 CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2
  CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5
  CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2
  CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6
  CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10
  CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14
  CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18
  CL3_Verify_BridgeDecl_19 CL3_Verify_Cached_BlockRunC_1 CL3_Verify_Cached_BlockRunC_2
  CL3_Verify_Cached_BlockRunC_3 CL3_Verify_Cached_BlockRunC_4 CL3_Verify_Cached_BlockRunC_5
  CL3_Kernel_CheckerBase_1 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3
  CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7
  CL3_Verify_Cached_Grind_8 CL3_Verify_Inductives_TargetAuxFire_1 CL3_Verify_Inductives_TargetAuxFire_2
  CL3_Verify_Inductives_TargetAuxFire_3 CL3_Verify_Inductives_TargetAuxFire_4
  CL3_Verify_Inductives_TargetAuxFire_5 CL3_Verify_Inductives_TargetAuxFire_6 CL3_Verify_Cached_TargetRecC_1
  CL3_Verify_Cached_TargetRecC_2 CL3_Verify_Cached_TargetRecC_3 CL3_Verify_Cached_TargetRecC_4
  CL3_Verify_Cached_TargetRecC_5 CL3_Verify_Cached_TargetRecC_6 CL3_Verify_Cached_TargetRecC_7
  CL3_Verify_Cached_TargetRecC_8 CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2
  CL3_Verify_Cached_GenRecC_3 CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5
  CL3_Verify_Cached_GenRecC_6 CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8
  CL3_Verify_Cached_GenRecC_9 CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11
  CL3_Verify_Cached_GenRecC_12 CL3_Verify_Cached_GenRecC_13 CL3_Verify_Cached_GenRecC_14
  CL3_Verify_Cached_GenRecC_15 CL3_Verify_Cached_GenRecC_16 CL3_Verify_Cached_GenRecC_17
  CL3_Verify_Cached_GenRecC_18 CL3_Verify_Cached_GenRecC_19 CL3_Verify_Cached_GenRecC_20
  CL3_Verify_Cached_GenRecC_21 CL3_Verify_Cached_GenRecC_22 CL3_Verify_Cached_GenRecC_23
  CL3_Verify_Cached_GenRecC_24 CL3_Verify_Cached_GenRecC_25 CL3_Verify_Cached_GenRecC_26
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem class_mem_filterMap[local]:
  !xs f y. MEM y (CL_List_filterMap f xs) ==> ?x. MEM x xs /\ f x = SOME y
Proof
  Induct >- simp [CL_List_filterMap_def] >>
  rpt gen_tac >> rename1 `MEM y (CL_List_filterMap f (x::xs)) ==> _` >>
  first_x_assum (qspecl_then [`f`, `y`] assume_tac) >>
  Cases_on `f x` >> simp [CL_List_filterMap_def] >> strip_tac >>
  metis_tac []
QED

(* Lean: ConLeche.Cached.mem_classSeeds  Verify_Cached_GenRecC.lean:950 *)
Theorem CL_Cached_mem_classSeeds:
  !(ctx:CL_NestCtx) (holes:CL_Expr list) (Ms:CL_TargetMajor list) (s:CL_NestKey # num).
    MEM s (CL_classSeeds ctx holes Ms) ==>
    (?(M:CL_TargetMajor).
       MEM M Ms /\ M.member = NONE /\ s = CL_nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc)
Proof
  rw [CL_classSeeds_def] >>
  drule class_mem_filterMap >> strip_tac >>
  rename1 `MEM M Ms` >> qexists_tac `M` >>
  Cases_on `M.member` >> fs []
QED

(* Lean: ConLeche.Cached.ruleEnv  Verify_Cached_GenRecC.lean:962 *)
Definition CL_Cached_ruleEnv_def:
  (CL_Cached_ruleEnv : CL_BlockShape -> CL_TargetMajor list -> CL_ConstantVal list -> num list -> CL_Env -> CL_Env)
    (p:CL_BlockShape)
    (Ms:CL_TargetMajor list)
    (cvGs:CL_ConstantVal list)
    (recCls:num list)
    (env:CL_Env) =
    CL_consBlockRecsBare p 0
      (MAP
         (\(x:CL_ConstantVal # num).
            let ((cv:CL_ConstantVal), (c:num)) = x in
            (cv, (CL_List_getD Ms c CL_instInhabitedTargetMajor).nIdx))
         (ZIP (cvGs, recCls)))
      env
End

(* Lean: ConLeche.Cached.classFeR_mkFEnv  Verify_Cached_GenRecC.lean:967 *)
Theorem CL_Cached_classFeR_mkFEnv:
  !(p:CL_BlockShape) (Ms:CL_TargetMajor list) (cvGs:CL_ConstantVal list) (recCls:num list) (env:CL_Env).
    CL_classFeR p Ms cvGs recCls (CL_mkFEnv env) = CL_mkFEnv (CL_Cached_ruleEnv p Ms cvGs recCls env)
Proof
  simp [CL_classFeR_def, CL_Cached_ruleEnv_def, CL_consBlockRecsBareF_mkFEnv]
QED

Theorem class_zip_mem_fst[local]:
  !xs ys z. MEM z (ZIP (xs, ys)) ==> MEM (FST z) xs
Proof
  Induct >- simp [listTheory.ZIP_def] >>
  rpt gen_tac >> rename1 `MEM z (ZIP (x::xs,ys)) ==> _` >>
  Cases_on `ys` >- simp [listTheory.ZIP_def] >>
  rewrite_tac [listTheory.ZIP_def, MEM] >> strip_tac >> fs [] >>
  first_x_assum (drule_then assume_tac) >> simp []
QED

(* Lean: ConLeche.Cached.envWF_ruleEnv  Verify_Cached_GenRecC.lean:972 *)
Theorem CL_Cached_envWF_ruleEnv:
  !(mode:CL_CheckMode) (env2:CL_Env).
    CL_EnvWF env2 ==>
    (!(p:CL_BlockShape) (g:CL_ClassGen) (k:num) (cvRis:CL_ConstantVal list) (cls:num list) (cvGs:CL_ConstantVal list).
       CL_Cached_Runs (CL_classRecTysOk_FueledM (CL_fueledOpsM mode) (CL_mkFEnv env2) g k p.recs cvRis cls)
         cvGs ==>
       (!(Ms:CL_TargetMajor list) (recCls:num list). CL_EnvWF (CL_Cached_ruleEnv p Ms cvGs recCls env2)))
Proof
  simp [CL_Cached_Runs_def] >> rpt strip_tac >>
  `CL_FEnv_ok (CL_mkFEnv env2)` by simp [CL_FEnv_ok_mkFEnv] >>
  fs [CL_classRecTysOk_datF] >>
  drule_all CL_classRecTysOk_run >> strip_tac >>
  `!cv. MEM cv cvGs ==>
     CL_classConstOk_CheckM (CL_fueledOps mode FF) (CL_mkFEnv env2) cv = CL_Except_ok ()`
    by (rw [MEM_EL] >>
        `oEL n p.recs = SOME (EL n p.recs)` by fs [oEL_EQ_EL] >>
        qpat_x_assum `!i rc. _` (qspecl_then [`n`, `EL n p.recs`] mp_tac) >>
        simp [] >> strip_tac >>
        fs [oEL_EQ_EL, CL_ClassRecTyRun_def] >> metis_tac []) >>
  `!c. MEM c
         (MAP (\(cv, j). (cv, (CL_List_getD Ms j CL_instInhabitedTargetMajor).nIdx))
              (ZIP (cvGs, recCls))) ==>
       CL_classConstOk_CheckM (CL_fueledOps mode FF) (CL_mkFEnv env2) (FST c) = CL_Except_ok ()`
    by (rw [MEM_MAP] >> PairCases_on `y` >> fs [] >>
        drule class_zip_mem_fst >> simp [] >> metis_tac []) >>
  rw [CL_Cached_ruleEnv_def] >> irule CL_Cached_envWF_consBlockRecsBare >>
  simp [] >> rpt strip_tac >>
  metis_tac [CL_classConstOk_typeWF, CL_classConstOk_litShapeAt]
QED

(* Lean: ConLeche.Cached.listAll_targetMajScoped  Verify_Cached_GenRecC.lean:1002 *)
Theorem CL_Cached_listAll_targetMajScoped:
  !(nP:num) (Ms:CL_TargetMajor list).
    CL_Cached_ListAll (CL_Cached_ClassMajScoped nP) Ms ==> CL_Cached_ListAll CL_Cached_TargetMajScoped Ms
Proof
  simp [CL_Cached_ListAll_def, CL_Cached_ClassMajScoped_def] >> metis_tac []
QED
