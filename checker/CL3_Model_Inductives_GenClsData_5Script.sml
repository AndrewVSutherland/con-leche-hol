Theory CL3_Model_Inductives_GenClsData_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_StructParts CLT_Kernel_Env CLT_Kernel_Level
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_BlockRec
  CLT_Term_Syntax CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_GenRec CL_Verify_Shift_1 CLT_Kernel_ExprOps
  CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CLT_Verify_Level
  CLT_Verify_Shift CLT_Verify_Denote CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs CLT_Semantics_WellDenoted
  CLT_Model_Env_Laws CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2
  CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5
  CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8
  CL3_Model_Inductives_GenRecPreRun_1 CL3_Model_Inductives_GenRecPreRun_2 CL3_Model_Inductives_GenRecPreRun_3
  CL3_Model_Inductives_GenRecPreRun_4 CL3_Model_Inductives_GenRecPreRun_5 CL3_Model_Inductives_GenRecPreRun_6
  CL3_Model_Inductives_GenRecPreRun_7 CL3_Model_Inductives_GenRecPreRun_8 CL3_Model_Inductives_GenRecPreRun_9
  CL3_Model_Inductives_GenRecPreRun_10 CL3_Model_Inductives_TargetRuleData_1
  CL3_Model_Inductives_GenRecAssembly_1 CL3_Model_Inductives_GenRecAssembly_2 CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
  CL3_Model_Inductives_BlockRecPreRun_17 CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Inductives_TargetOutRows_1 CL3_Model_Inductives_TargetOutRows_2
  CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_ContInst_1 CL3_Model_Inductives_ContInst_2
  CL3_Model_Inductives_ContInst_3 CL3_Model_Inductives_ContInst_4 CL3_Semantics_Inductives_FieldsEqOn_1
  CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Model_Inductives_TargetIhData_1 CL3_Model_Inductives_TargetIhData_2
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Inductives_GenClsSem_1
  CL3_Model_Inductives_GenClsSem_2 CL3_Model_Inductives_GenClsSem_3 CL3_Model_Inductives_GenClsSem_4
  CL3_Model_Inductives_GenClsSem_5 CL3_Model_Inductives_GenClsSem_6 CL3_Model_Inductives_GenClsSem_7
  CL3_Model_Inductives_GenClsSem_8 CL3_Model_Inductives_GenClsSem_9 CL3_Model_Inductives_GenClsSem_10
  CL3_Model_Inductives_GenClsSem_11 CL3_Model_Inductives_GenClsSem_12 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_SubstAV_1
  CL3_Semantics_SubstAV_2 CL3_Model_Inductives_ContInstRule_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2
  CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4 CL3_Model_Inductives_GenRecPre_1
  CL3_Model_Inductives_GenRecPre_2 CL3_Model_Inductives_GenRecPre_3 CL3_Model_Inductives_GenRecPre_4
  CL3_Model_Inductives_GenRecPre_5 CL3_Model_Inductives_GenRecPre_6 CL3_Model_Inductives_GenRecPre_7
  CL3_Model_Inductives_GenRecPre_8 CL3_Model_Inductives_GenRecPre_9 CL3_Model_Inductives_GenRecPre_10
  CL3_Model_Inductives_GenRecPre_11 CL3_Model_Inductives_GenRecPre_12 CL3_Model_Inductives_GenRecPre_13
  CL3_Model_Inductives_GenRecPre_14 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Model_Inductives_BlockRecLaw_1
  CL3_Model_Inductives_BlockRecLaw_2 CL3_Model_Inductives_BlockRecLaw_3 CL3_Model_Inductives_BlockRecLaw_4
  CL3_Model_Inductives_BlockRecLaw_5 CL3_Model_Inductives_BlockRecLaw_6 CL3_Model_Inductives_BlockRecLaw_7
  CL3_Model_Inductives_BlockRecLaw_8 CL3_Model_Inductives_BlockRecLaw_9 CL3_Model_Inductives_BlockRecLaw_10
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Model_Inductives_GenRecClasses_1 CL3_Model_Inductives_GenRecClasses_2
  CL3_Model_Inductives_GenRecClasses_3 CL3_Model_Inductives_GenRecClasses_4 CL3_Model_Inductives_GenClsData_1
  CL3_Model_Inductives_GenClsData_2 CL3_Model_Inductives_GenClsData_3 CL3_Model_Inductives_GenClsData_4
  CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genOutNZ  Model_Inductives_GenClsData.lean:410 *)
Theorem CL_Model_genOutNZ:
  !(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list)
       (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
    (!(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
       CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out (FST (R)) (FST (SND (R))) (FST (SND (SND (R)))) (FST (SND (SND (SND (R))))) (FST (SND (SND (SND (SND (R)))))) (FST (SND (SND (SND (SND (SND (R))))))) (FST (SND (SND (SND (SND (SND (SND (R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (R))))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) ==>
       (!(c:num).
          c < LENGTH (CL_tgtRs out) ==>
          (CL_Model_tgtMajor out c).member = NONE ==>
          (!(psi:CL_Name -> num).
             CL_Level_eval psi (CL_structElimLevel pp.elim pp.large) <> 0 ==>
             CL_Level_isNeverZero pp.resSort)))
Proof
  rpt strip_tac >>
  qspecl_then [‘FF’,‘env1’,‘envC’,‘pp’,‘nb’,‘pos’,‘block’,‘out’,‘R’] mp_tac CL_Model_genRun_at >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then ‘c’ mp_tac) >> simp [] >> strip_tac >>
  qspecl_then [‘FF’,‘env1’,‘envC’,‘pp’,‘nb’,‘pos’,‘block’,‘out’,‘R’] mp_tac CL_Model_genRun_cls_lt >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then ‘c’ mp_tac) >> simp [] >> strip_tac >>
  qspecl_then [‘FF’,‘env1’,‘envC’,‘pp’,‘nb’,‘pos’,‘block’,‘out’,‘R’] mp_tac CL_Model_genRun_class >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then ‘CL_Model_genClsOf (FST (SND R)) c’ mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  fs [CL_List_getD_def, CL_Option_getD_def] >>
  ‘M0.member = NONE’ by first_assum ACCEPT_TAC >>
  ‘EXISTS (\x:CL_TargetMajor. IS_NONE x.member)
    (FST (SND (SND (SND (SND (SND R))))))’ by
    (simp [EXISTS_MEM] >> qexists_tac ‘M0’ >> simp [MEM_EL] >> qexists_tac ‘CL_Model_genClsOf (FST (SND R)) c’ >> fs [oEL_EQ_EL]) >>
  ‘pp.large’ by (irule CL_Model_genLarge_of_ne >> qexists_tac ‘psi’ >> first_assum ACCEPT_TAC) >>
  ‘CL_blockLargeElimAllowed pp
    (nb \/ EXISTS (\x:CL_TargetMajor. IS_NONE x.member)
      (FST (SND (SND (SND (SND (SND R)))))))’ by fs [CL_GenRecRun_def] >>
  qpat_x_assum ‘CL_blockLargeElimAllowed _ _’ mp_tac >>
  ASM_REWRITE_TAC [CL_blockLargeElimAllowed_def]
QED

(* Lean: ConLeche.Model.genCount  Model_Inductives_GenClsData.lean:434 *)
Theorem CL_Model_genCount:
  !(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list)
       (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
    (!(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
       CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out (FST (R)) (FST (SND (R))) (FST (SND (SND (R)))) (FST (SND (SND (SND (R))))) (FST (SND (SND (SND (SND (R)))))) (FST (SND (SND (SND (SND (SND (R))))))) (FST (SND (SND (SND (SND (SND (SND (R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (R))))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) ==>
       (!(psi:CL_Name -> num).
          CL_Level_eval psi (CL_structElimLevel pp.elim pp.large) <> 0 ==>
          CL_Level_eval psi pp.resSort = 0 ==>
          pp.large /\ CL_BlockShape_numCtors pp <= 1))
Proof
  rpt strip_tac >>
  ‘pp.large’ by metis_tac [CL_Model_genLarge_of_ne] >>
  ‘CL_blockLargeElimAllowed pp
    (nb \/ EXISTS (\x:CL_TargetMajor. IS_NONE x.member)
      (FST (SND (SND (SND (SND (SND R)))))))’ by fs [CL_GenRecRun_def] >>
  drule CL_Model_blockLargeElim_counting >>
  disch_then (qspec_then ‘psi’ mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.genCls_openCrest  Model_Inductives_GenClsData.lean:461 *)
Theorem CL_Model_genCls_openCrest:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list)
       (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
       (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
       (d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
          CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out (FST (R)) (FST (SND (R))) (FST (SND (SND (R)))) (FST (SND (SND (SND (R))))) (FST (SND (SND (SND (SND (R)))))) (FST (SND (SND (SND (SND (SND (R))))))) (FST (SND (SND (SND (SND (SND (SND (R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (R))))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) ==>
          CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) ==>
          (!(c:num) (j:num).
             c < LENGTH (CL_tgtRs out) ==>
             j < CL_Model_blockRecNCt (CL_tgtRs out) c ==>
             (!(cvI:CL_ConstantVal).
                CL_Model_GenClsRd L envC mpC d Dc mc cvc pp out c cvI ==>
                pp.nP <= CL_BlockShape_rulePrefixAt pp c ==>
                (!(psi:CL_Name -> num) (ctor:CL_ConstantVal # num).
                   oEL j (CL_Model_tgtMajor out c).ctors = SOME ctor ==>
                   ?(ab:CL_Term_Term list) (body:CL_Term_Term).
                     LENGTH ab = SND ctor /\
                     CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j =
                       CL_Term_Term_substTele (CL_Model_instTau L envC mpC psi (CL_Model_tgtClsD d Dc out c) (CL_Model_tgtMajor out c).lvls (CL_Model_tgtRP pp c) (CL_Model_tgtMajor out c).ds) 0 ab /\
                     CL_Verify_denote (FST mpC) envC psi (CL_Model_tgtRP pp c) (CL_Model_tgtCrest out c j) =
                       SOME (CL_Semantics_mkPisAV (CL_Term_Term_substTele (CL_Model_instTau L envC mpC psi (CL_Model_tgtClsD d Dc out c) (CL_Model_tgtMajor out c).lvls (CL_Model_tgtRP pp c) (CL_Model_tgtMajor out c).ds) 0 ab) body))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qspecl_then [‘FF’,‘env1’,‘envC’,‘pp’,‘nb’,‘pos’,‘block’,‘out’,‘R’] mp_tac CL_Model_genRun_frame >>
  impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘c’,‘j’] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (Q.X_CHOOSE_THEN ‘cls’ (Q.X_CHOOSE_THEN ‘ctorFrame’
    (Q.X_CHOOSE_THEN ‘fvs’ (Q.X_CHOOSE_THEN ‘cb’ strip_assume_tac)))) >>
  ‘ctorFrame = ctor’ by metis_tac [optionTheory.SOME_11] >>
  qpat_x_assum ‘ctorFrame = ctor’ SUBST_ALL_TAC >>
  qpat_x_assum ‘CL_Model_GenClsRd _ _ _ _ _ _ _ _ _ _ _’
    (strip_assume_tac o REWRITE_RULE [CL_Model_GenClsRd_def]) >>
  qpat_x_assum ‘!j ctor. oEL j _ = SOME ctor ==> _’ (qspecl_then [‘j’,‘ctor’] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  ‘!(x:CL_Expr). MEM x (CL_Model_tgtMajor out c).ds ==>
    CL_Expr_WScoped (CL_Model_tgtRP pp c) x /\ CL_Expr_looseBVarsBounded 0 x’ by
    (rpt strip_tac >> fs [CL_BlockShape_rulePrefixAt_def, CL_Model_tgtRP_def] >>
     metis_tac [CL_Expr_WScoped_mono]) >>
  ‘LENGTH ((CL_Model_tgtClsD d Dc out c).params
       (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls)) =
    LENGTH (CL_Model_tgtMajor out c).ds’ by metis_tac [] >>
  ‘CL_instPisWith (CL_Model_tgtMajor out c).ds
    (CL_Expr_instantiateLevelParams (FST ctor).levelParams (CL_Model_tgtMajor out c).lvls (FST ctor).type) =
    SOME (CL_Model_tgtCrest out c j)’ by
    (qpat_x_assum ‘CL_ClassCtorRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _’
       (mp_tac o REWRITE_RULE [CL_ClassCtorRun_def]) >>
     metis_tac []) >>
  qspec_then ‘L’ (fn th => mp_tac (Q.SPECL [‘envC’,‘psi’,‘mpC’] (UNDISCH th))) CL_Model_instCtor_open >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then ‘CL_Model_tgtClsD d Dc out c’ mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then ‘cvI.levelParams’ mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then ‘(CL_Model_tgtMajor out c).lvls’ mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘CL_Model_tgtRP pp c’,‘(CL_Model_tgtMajor out c).ds’] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then ‘CL_Model_tgtOutDsa (FST mpC) envC pp out psi c’ mp_tac) >>
  impl_tac >- metis_tac [] >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘CL_Model_tgtClsM mc pp out c’,‘j’] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘FST ctor’,‘SND ctor’,‘iT’] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then ‘CL_Model_tgtCrest out c j’ mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘fvs’,‘cb’] mp_tac) >>
  impl_tac >- metis_tac [] >> strip_tac >>
  fs [CL_Model_tgtFdomsAV_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.genRow3_core  Model_Inductives_GenClsData.lean:508 *)
Theorem CL_Model_genRow3_core:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (pp:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (psi:CL_Name -> num) (rho:num -> 'V).
          CL_Model_GenClsSplit L envC pp out mpC d Dc mc cvc psi rho ==>
          CL_Model_GenClsDec L envC pp out mpC d Dc mc cvc psi rho ==>
          CL_Model_GenClsDecInv L envC pp out mpC d Dc mc cvc psi rho ==>
          (!(c:num) (i:num).
             c < LENGTH (CL_tgtRs out) ==>
             i < CL_Model_blockRecNCt (CL_tgtRs out) c ==>
             (!(xs:'V list) (is:'V list) (fs:'V list) (x:'V).
                LENGTH xs = CL_BlockShape_rulePrefixAt pp c ==>
                LENGTH is = (CL_Model_tgtMajor out c).nIdx ==>
                CL_Semantics_SpineFit L rho (CL_Model_blockRecRdsAV (FST mpC) envC pp (CL_tgtRs out) psi c)
                  (xs ++ (is ++ [x])) ==>
                CL_Semantics_SpineFit L rho
                  (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c)
                  xs ==>
                CL_Model_tgtClsFit L d Dc mc cvc (FST mpC) envC pp out psi rho xs c
                  (CL_Model_tgtClsTup L d Dc mc cvc pp out psi c is)
                  i
                  fs ==>
                x = CL_Model_tgtClsInj d Dc mc cvc pp out psi c i fs ==>
                CL_Semantics_SpineFit L rho
                  (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c ++
                     CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c i)
                  (xs ++ fs) /\
                MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho))
                  (CL_Model_tgtEsAV pp out (FST mpC) envC psi c i) =
                  is /\
                CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho)
                  (CL_Model_tgtMkAV pp out (FST mpC) envC psi c i) =
                  x))))
Proof
  rpt (gen_tac ORELSE disch_tac) >> fs [CL_Model_GenClsSplit_def, CL_Model_GenClsDec_def, CL_Model_GenClsDecInv_def] >>
  qpat_x_assum ‘!c. _ ==> !xs is x. _’ (qspecl_then [‘c’] mp_tac) >> simp [] >>
  disch_then (qspecl_then [‘xs’,‘is’,‘CL_Model_tgtClsInj d Dc mc cvc pp out psi c i fs’] mp_tac) >>
  simp [] >> strip_tac >>
  qpat_x_assum ‘!c. _ ==> !j. _ ==> !xs t fs. _’ (qspec_then ‘c’ mp_tac) >> simp [] >>
  disch_then (qspec_then ‘i’ mp_tac) >> simp [] >>
  disch_then (qspecl_then [‘xs’,‘CL_Model_tgtClsTup L d Dc mc cvc pp out psi c is’,‘fs’] mp_tac) >>
  simp [] >> strip_tac >>
  ‘CL_Semantics_SpineFit L rho
    (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c ++
       CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c i) (xs ++ fs)’ by
    (irule CL_Semantics_SpineFit_append >> simp []) >>
  ‘LENGTH xs = LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c)’ by
    metis_tac [CL_Semantics_SpineFit_length_eq] >>
  ‘CL_Model_tgtClsLive L d Dc cvc (FST mpC) envC pp out psi rho xs c’ by
    metis_tac [CL_Model_tgtClsIs_guard] >>
  qpat_x_assum ‘!c. _ ==> !j. _ ==> !xs fs. _’ (qspec_then ‘c’ mp_tac) >> simp [] >>
  disch_then (qspec_then ‘i’ mp_tac) >> simp [] >>
  disch_then (qspecl_then [‘xs’,‘fs’] mp_tac) >> simp [] >> strip_tac >>
  metis_tac []
QED

(* Lean: ConLeche.Model.genRow3_frame  Model_Inductives_GenClsData.lean:552 *)
Theorem CL_Model_genRow3_frame:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (envC:CL_Env) (pp:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
       (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL j (CL_tgtRs out) = SOME r ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V) (xs:CL_Term_Term list) (maj:CL_Term_Term) (restR:CL_Term_Term).
             LENGTH xs = CL_BlockShape_majorIdxAt pp j ==>
             CL_Model_TeleFitPA L rho (CL_Model_blockRecTyAV (FST mpC) envC (CL_tgtRs out) psi j)
               (xs ++ [maj])
               restR ==>
             CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi j)
               (MAP (CL_Semantics_interp L rho) (TAKE (CL_BlockShape_rulePrefixAt pp j) xs)) /\
             CL_Semantics_SpineFit L rho (CL_Model_blockRecRdsAV (FST mpC) envC pp (CL_tgtRs out) psi j)
               (MAP (CL_Semantics_interp L rho) (TAKE (CL_BlockShape_rulePrefixAt pp j) xs) ++
                  (MAP (CL_Semantics_interp L rho) (DROP (CL_BlockShape_rulePrefixAt pp j) xs) ++
                     [CL_Semantics_interp L rho maj])) /\
             LENGTH (MAP (CL_Semantics_interp L rho) (TAKE (CL_BlockShape_rulePrefixAt pp j) xs)) =
               CL_BlockShape_rulePrefixAt pp j /\
             LENGTH (MAP (CL_Semantics_interp L rho) (DROP (CL_BlockShape_rulePrefixAt pp j) xs)) =
               (CL_Model_tgtMajor out j).nIdx)))
Proof
  rpt strip_tac
  >- (irule CL_Model_blockRuleHspPref_run >> metis_tac [])
  >- (
    ONCE_REWRITE_TAC [APPEND_ASSOC] >> PURE_REWRITE_TAC [GSYM MAP_APPEND, TAKE_DROP] >>
    qspec_then ‘L’ (fn th => mp_tac (Q.SPECL [‘envC’,‘mpC’] (UNDISCH th))) CL_Model_recStage_tyPis >>
    impl_tac >- simp [] >>
    disch_then (qspecl_then [‘pp’,‘CL_tgtRs out’,‘FF’] mp_tac) >> simp [] >>
    disch_then (qspecl_then [‘j’,‘r’] mp_tac) >> simp [] >>
    disch_then (qspec_then ‘psi’ strip_assume_tac) >>
    qspec_then ‘L’ (fn th => mp_tac (Q.SPECL [‘envC’,‘mpC’] (UNDISCH th))) CL_Model_spineFit_blockRecTy >>
    impl_tac >- simp [] >>
    disch_then (qspecl_then [‘pp’,‘CL_tgtRs out’,‘FF’] mp_tac) >> simp [] >>
    disch_then (qspecl_then [‘j’,‘r’] mp_tac) >> simp [] >>
    disch_then (qspecl_then [‘psi’,‘rho’,‘xs ++ [maj]’,‘restR’,
      ‘CL_Model_blockRecTyAV (FST mpC) envC (CL_tgtRs out) psi j’] mp_tac) >>
    simp [ADD1])
  >- (
    simp [LENGTH_TAKE_EQ] >>
    drule_all CL_Model_genRec_mI >> numLib.ARITH_TAC)
  >- (
    drule_all CL_Model_genRec_mI >>
    drule CL_Model_tgtRs_getElemQ >>
    simp [CL_tgtMajorsOf_def, CL_Model_tgtMajor_def] >>
    strip_tac >> strip_tac >> gvs [] >> numLib.ARITH_TAC)
QED
