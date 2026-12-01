Theory CL3_Model_Inductives_BlockRecLaw_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_EnvModel
  CLT_Model_Env_Laws CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_Denote_OpenVars CLT_Verify_Level CLT3_Kernel_Env CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CLT_Verify_Inductives_NestedRead CLT_SetTheory_Derive_Univ CL_Verify_InferLemmas_1
  CL_Verify_EnvWF_1 CLT_Kernel_Inductives_IotaEq CLT_Verify_EnvWF CLT_Model_Currency
  CL3_Model_Inductives_BlockStageRec_1 CL3_Model_Inductives_BlockStageRec_2
  CL3_Model_Inductives_BlockStageRec_3 CL3_Model_Inductives_BlockStageRec_4
  CL3_Model_Inductives_BlockStageRec_5 CL3_Model_Inductives_BlockStageRec_6 CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2
  CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3
  CL3_Model_Inductives_BlockRecMem_4 CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2
  CL3_Verify_Inductives_RecStage_3 CL3_Model_RecRulesCons_1 CL3_Model_RecRulesCons_2 CL3_Model_RecRulesCons_3
  CL3_Model_RecRulesCons_4 CL3_Model_RecRulesCons_5 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Model_Env_Laws_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Model_Inductives_BlockRecLaw_1 CL3_Model_Inductives_BlockRecLaw_2 CLT_Verify_EnvPreds
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem prefix_pin_bound[local]:
  CL_EnvWF env /\
  CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
  MEM rl rules /\ rl.fire = CL_RecRuleFire_nested lvls pins ==>
  CL_Verify_ConstsBound env
    (CL_Verify_openRev 0 rP
      (CL_Expr_instantiateLevelParams cv.levelParams us
        (CL_List_getD pins i CL_instInhabitedExpr)))
Proof
  strip_tac >>
  irule CL_Model_constsBound_openRev >>
  irule CL_Verify_constsBound_of_constsResolve >>
  simp [CL_Expr_constsResolve_instantiateLevelParams] >>
  Cases_on `i < LENGTH pins` >>
  gvs [CL_List_getD_def, oEL_THM, CL_Option_getD_def,
       CL_instInhabitedExpr_def, CL_Expr_constsResolve_def] >>
  `MEM (CL_ConstantInfo_recInfo cv mI rP isK rules) env.consts` by
    metis_tac [CL_Env_findQ_mem] >>
  `CL_ConstWF env (CL_ConstantInfo_recInfo cv mI rP isK rules)` by
    (qpat_x_assum `CL_EnvWF _`
       (mp_tac o CONJUNCT1 o REWRITE_RULE [CL_EnvWF_def]) >> simp []) >>
  `CL_NestedRead (\x. CL_Expr_constsResolve env x) cv.levelParams cv.type
      mI rP (LENGTH pins) lvls pins` by
    (qpat_x_assum `CL_ConstWF _ _` mp_tac >>
     simp [CL_ConstWF_def] >> metis_tac []) >>
  qpat_x_assum `CL_NestedRead _ _ _ _ _ _ _ _` mp_tac >>
  simp [CL_NestedRead_def] >> metis_tac [MEM_EL]
QED

Theorem prefix_inst_type_unique[local]:
  !(L:'V CL_SetTheory_ops) env m phi n ci us m' env' ta.
  CL_EnvWF env /\ CL_Model_ConstType L env m phi /\
  CL_Env_findQ env n = SOME ci /\
  LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams /\
  (!e a. CL_Verify_ConstsBound env e /\ CL_Verify_denote m env phi 0 e = SOME a ==>
         CL_Verify_denote m' env' phi 0 e = SOME a) /\
  CL_Verify_denote m' env' phi 0
    (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
      (CL_ConstantInfo_toConstantVal ci).type) = SOME ta ==>
  CL_Verify_denote m env phi 0
    (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
      (CL_ConstantInfo_toConstantVal ci).type) = SOME ta
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `CL_Model_ConstType _ _ _ _`
    (qspecl_then [`0`, `n`, `ci`, `us`] mp_tac o
     REWRITE_RULE [CL_Model_ConstType_def]) >>
  simp [] >> strip_tac >>
  `MEM ci env.consts` by metis_tac [CL_Env_findQ_mem] >>
  `CL_Verify_ConstsBound env
    (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
      (CL_ConstantInfo_toConstantVal ci).type)` by
    metis_tac [CL_Model_constsBound_instType] >>
  metis_tac [SOME_11]
QED

(* Lean: ConLeche.Model.recRuleFit_consBlockRecsR_prefix  Model_Inductives_BlockRecLaw.lean:251 *)
Theorem CL_Model_recRuleFit_consBlockRecsR_prefix:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (envC:CL_Env) (acv:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==> CL_Env_findQ envC (FST r).name = NONE) ==>
       (!(n:CL_Name).
          (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             MEM r rs ==> n <> (FST r).name) ==>
          acv n = FST mpC n) ==>
       (!(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L (CL_consBlockRecsR R q 0 rs envC) m3 ==>
          m3 = acv ==>
          (!(phi:CL_Name -> num) (n:CL_Name) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
             CL_Env_findQ envC n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
             (!(rl:CL_RecRule).
                MEM rl rules ==>
                CL_Model_RecRuleFit L envC (FST mpC) phi cv mI rP rl ==>
                CL_Model_RecRuleFit L (CL_consBlockRecsR R q 0 rs envC) m3 phi cv mI rP rl))))
Proof
  rpt strip_tac >> qpat_x_assum `m3 = acv` SUBST_ALL_TAC >>
  `CL_EnvWF envC` by fs [CL_Model_EnvModel_def] >>
  `CL_RecCtorsStored envC` by fs [CL_Model_EnvModel_def] >>
  `!psi d e a. CL_Verify_ConstsBound envC e /\
    CL_Verify_denote (FST mpC) envC psi d e = SOME a ==>
    CL_Verify_denote acv (CL_consBlockRecsR R q 0 rs envC) psi d e = SOME a` by
    (qspecl_then [`R`, `q`, `rs`, `envC`, `acv`, `FST mpC`] mp_tac
       CL_Model_denote_consBlockRecsR_mono >>
     asm_simp_tac bool_ss [AND_IMP_INTRO]) >>
  `?cv0 cp0 cf0 it0. CL_Env_findQ envC rl.ctor =
      SOME (CL_ConstantInfo_ctorInfo cv0 cp0 cf0 it0)` by
    (qpat_x_assum `CL_RecCtorsStored _`
       (qspecl_then [`n`, `cv`, `mI`, `rP`, `isK`, `rules`] mp_tac o
        REWRITE_RULE [CL_RecCtorsStored_def]) >>
     simp [] >> disch_then (qspec_then `rl` mp_tac) >> simp []) >>
  `CL_Env_findQ (CL_consBlockRecsR R q 0 rs envC) rl.ctor =
      SOME (CL_ConstantInfo_ctorInfo cv0 cp0 cf0 it0)` by
    (qspecl_then [`R`, `q`, `rs`, `envC`] mp_tac CL_Model_findQ_consBlockRecsR_keep >>
     simp [] >> disch_then (qspecl_then [`rl.ctor`, `CL_ConstantInfo_ctorInfo cv0 cp0 cf0 it0`] mp_tac) >>
     simp []) >>
  `!cj cp cf it. CL_Env_findQ (CL_consBlockRecsR R q 0 rs envC) rl.ctor =
    SOME (CL_ConstantInfo_ctorInfo cj cp cf it) ==>
    CL_Env_findQ envC rl.ctor = SOME (CL_ConstantInfo_ctorInfo cj cp cf it)` by
    metis_tac [] >>
  `acv rl.ctor = FST mpC rl.ctor` by metis_tac [NOT_SOME_NONE] >>
  `CL_Model_ConstType L envC (FST mpC) phi` by
    metis_tac [CL_Model_EnvModelM_constType] >>
  qpat_x_assum `CL_Model_RecRuleFit _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_RecRuleFit_def]) >>
  PURE_REWRITE_TAC [CL_Model_RecRuleFit_def] >> conj_tac
  >- (fs [CL_Model_RecRuleLevels_def] >> metis_tac []) >>
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Env_findQ envC rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT)` by
     metis_tac [] >>
  `CL_Verify_denote (FST mpC) envC phi 0
    (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) = SOME TVa` by
    (qspecl_then [`L`, `envC`, `FST mpC`, `phi`, `n`,
        `CL_ConstantInfo_recInfo cv mI rP isK rules`, `us`, `acv`,
        `CL_consBlockRecsR R q 0 rs envC`, `TVa`] mp_tac prefix_inst_type_unique >>
     simp [CL_ConstantInfo_toConstantVal_def] >> metis_tac []) >>
  `CL_Verify_denote (FST mpC) envC phi 0
    (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type) = SOME TVja` by
    (qspecl_then [`L`, `envC`, `FST mpC`, `phi`, `rl.ctor`,
        `CL_ConstantInfo_ctorInfo cvj cnP cnF iT`, `usj`, `acv`,
        `CL_consBlockRecsR R q 0 rs envC`, `TVja`] mp_tac prefix_inst_type_unique >>
     simp [CL_ConstantInfo_toConstantVal_def] >> metis_tac []) >>
  `CL_Model_RuleParamsRead L envC (FST mpC) phi cv rP cnP us rl rho xs ps` by
    (qspecl_then [`envC`, `CL_consBlockRecsR R q 0 rs envC`, `FST mpC`]
       mp_tac (UNDISCH (Q.SPEC `L` CL_Model_RuleParamsRead_transport)) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `acv` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`phi`, `cv`, `cv`, `rP`, `cnP`, `us`, `us`,
                              `rl`, `rl`, `rho`, `xs`, `ps`] mp_tac) >>
     simp [] >> disch_then irule >> rpt (gen_tac ORELSE disch_tac) >>
     qpat_x_assum `!psi d e a. CL_Verify_ConstsBound _ e /\ _ ==> _` irule >>
     simp [] >> metis_tac [prefix_pin_bound]) >>
  qpat_x_assum `acv rl.ctor = _` SUBST1_TAC >>
  qpat_x_assum `!us. LENGTH us = LENGTH cv.levelParams ==> _`
    (qspec_then `us` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `TVa` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`cvj`,`cnP`,`cnF`,`iT`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `usj` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `TVja` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`rho`,`xs`,`ps`,`mid`] mp_tac) >>
  simp []
QED
