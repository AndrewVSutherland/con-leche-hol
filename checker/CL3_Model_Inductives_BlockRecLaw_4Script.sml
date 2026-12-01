Theory CL3_Model_Inductives_BlockRecLaw_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_EnvModel
  CLT_Model_Env_Laws CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_Denote_OpenVars CLT_Verify_Level CLT3_Kernel_Env CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CLT_Verify_Inductives_NestedRead CL_Verify_InferLemmas_1 CL_Verify_EnvWF_1
  CLT_Verify_EnvWF CLT_Verify_EnvPreds CLT_Model_Currency CL3_Model_Inductives_BlockStageRec_1 CL3_Model_Inductives_BlockStageRec_2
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
  CL3_Verify_Denote_ConstsBound_2 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Model_Inductives_BlockRecLaw_1 CL3_Model_Inductives_BlockRecLaw_2 CL3_Model_Inductives_BlockRecLaw_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.recRuleLaw_consBlockRecsR_prefix  Model_Inductives_BlockRecLaw.lean:317 *)
Theorem CL_Model_recRuleLaw_consBlockRecsR_prefix:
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
                CL_Model_RecRuleLaw L (CL_consBlockRecsR R q 0 rs envC) m3 phi n cv mI rP isK rl))))
Proof
  rpt strip_tac >>
  ‘CL_Model_RecRules L envC (FST mpC) phi’ by
    fs [CL_Model_EnvModelM_def] >>
  ‘CL_Model_RecRuleLaw L envC (FST mpC) phi n cv mI rP isK rl’ by
    (qpat_x_assum ‘CL_Model_RecRules _ _ _ _’ mp_tac >>
     rewrite_tac [CL_Model_RecRules_def] >>
     disch_then (qspecl_then [‘n’,‘cv’,‘mI’,‘rP’,‘isK’,‘rules’] mp_tac) >>
     simp []) >>
  ‘CL_Model_RecRuleExtra L (CL_consBlockRecsR R q 0 rs envC) m3 phi n cv mI rP isK rl’ by
    (irule CL_Model_recRuleExtra_consBlockRecsR_prefix >> metis_tac []) >>
  qpat_x_assum ‘CL_Model_RecRuleLaw _ envC _ _ _ _ _ _ _ _’ mp_tac >>
  rewrite_tac [CL_Model_RecRuleLaw_def] >> strip_tac >>
  ‘CL_Model_RecRuleFit L (CL_consBlockRecsR R q 0 rs envC) m3 phi cv mI rP rl’ by
    (irule CL_Model_recRuleFit_consBlockRecsR_prefix >> metis_tac []) >>
  ‘!x c. CL_Env_findQ envC x = SOME c ==> m3 x = FST mpC x’ by
    metis_tac [optionTheory.NOT_SOME_NONE] >>
  ‘!d e ea. CL_Verify_ConstsBound envC e /\
      CL_Verify_denote (FST mpC) envC phi d e = SOME ea ==>
      CL_Verify_denote m3 (CL_consBlockRecsR R q 0 rs envC) phi d e = SOME ea’ by
    (rpt strip_tac >> qsuff_tac
       ‘CL_Verify_denote acv (CL_consBlockRecsR R q 0 rs envC) phi d e = SOME ea’
     >- metis_tac [] >>
     irule CL_Model_denote_consBlockRecsR_mono >> metis_tac []) >>
  ‘CL_EnvWF envC’ by fs [CL_Model_EnvModel_def] >>
  ‘CL_Model_ConstType L envC (FST mpC) phi’ by
    (irule CL_Model_EnvModelM_constType >> metis_tac []) >>
  ‘!x ci us tv.
     CL_Env_findQ envC x = SOME ci /\
     LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams /\
     CL_Verify_denote m3 (CL_consBlockRecsR R q 0 rs envC) phi 0
       (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
          (CL_ConstantInfo_toConstantVal ci).type) = SOME tv ==>
     CL_Verify_denote (FST mpC) envC phi 0
       (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
          (CL_ConstantInfo_toConstantVal ci).type) = SOME tv’ by
    (rpt strip_tac >>
     ‘CL_Verify_ConstsBound envC
        (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
           (CL_ConstantInfo_toConstantVal ci).type)’ by
       metis_tac [CL_Model_constsBound_instType,CL_Env_findQ_mem] >>
     qpat_x_assum ‘CL_Model_ConstType _ _ _ _’ mp_tac >>
     rewrite_tac [CL_Model_ConstType_def] >>
     disch_then (qspecl_then [‘0’,‘x’,‘ci’,‘us’] mp_tac) >> simp [] >>
     disch_then strip_assume_tac >>
     metis_tac [optionTheory.SOME_11]) >>
  ‘CL_ConstWF envC (CL_ConstantInfo_recInfo cv mI rP isK rules)’ by
    (qpat_x_assum ‘CL_EnvWF envC’ mp_tac >>
     simp [CL_EnvWF_def] >> metis_tac [CL_Env_findQ_mem]) >>
  ‘CL_Expr_constsResolve envC rl.rhs /\
   (!lvls pins. rl.fire = CL_RecRuleFire_nested lvls pins ==>
     !pin. MEM pin pins ==> CL_Expr_constsResolve envC pin)’ by
    (qpat_x_assum ‘CL_ConstWF _ _’ mp_tac >>
     simp [CL_ConstWF_def,CL_NestedRead_def] >> metis_tac []) >>
  rw [CL_Model_RecRuleLaw_def] >>
  qpat_x_assum ‘!us. LENGTH us = LENGTH cv.levelParams ==> ?Ra. _’
    (qspec_then ‘us’ mp_tac) >> simp [] >> strip_tac >>
  qexists_tac ‘Ra’ >>
  conj_tac >-
    (first_x_assum irule >> simp [] >>
     irule CL_Verify_constsBound_of_constsResolve >>
     simp [CL_Expr_constsResolve_instantiateLevelParams]) >>
  conj_tac >- simp [] >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum ‘!lvls pins. _ ==> !i. _ ==> ?vpa. _’
        (qspecl_then [‘lvls’,‘pins’] mp_tac) >> simp [] >>
      disch_then (qspec_then ‘i’ mp_tac) >> simp [] >> strip_tac >>
      qexists_tac ‘vpa’ >> conj_tac
      >- (first_x_assum irule >> simp [] >>
          irule CL_Model_constsBound_openRev >>
          irule CL_Verify_constsBound_of_constsResolve >>
          simp [CL_Expr_constsResolve_instantiateLevelParams] >>
          metis_tac [CL_getD_mem]) >>
      rpt strip_tac >>
      ‘CL_Verify_denote (FST mpC) envC phi 0
         (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) = SOME TVa’ by
        (qpat_x_assum ‘!x ci us tv. CL_Env_findQ envC x = SOME ci /\ _ /\ _ ==> _’
           (qspecl_then [‘n’,‘CL_ConstantInfo_recInfo cv mI rP isK rules’,‘us’,‘TVa’] mp_tac) >>
         simp [CL_ConstantInfo_toConstantVal_def]) >>
      qpat_x_assum ‘!rho zs TVa restR. LENGTH zs = rP ==> _’
        (qspecl_then [‘rho’,‘zs’,‘TVa’,‘restR’] mp_tac) >> simp []) >>
  rpt gen_tac >> disch_tac >>
  ‘CL_Env_findQ envC rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT)’ by
    ( ‘CL_RecCtorsStored envC’ by fs [CL_Model_EnvModel_def] >>
      qpat_x_assum ‘CL_RecCtorsStored envC’ mp_tac >>
      rewrite_tac [CL_RecCtorsStored_def] >>
      disch_then (qspecl_then [‘n’,‘cv’,‘mI’,‘rP’,‘isK’,‘rules’] mp_tac) >>
      simp [] >> disch_then (qspec_then ‘rl’ mp_tac) >> simp [] >>
      disch_then strip_assume_tac >>
      ‘CL_Env_findQ (CL_consBlockRecsR R q 0 rs envC) rl.ctor =
          SOME (CL_ConstantInfo_ctorInfo cvj' cnP' cnF' TT)’ by
        (irule CL_Model_findQ_consBlockRecsR_keep >> simp []) >>
      fs []) >>
  ‘acv n = FST mpC n /\ acv rl.ctor = FST mpC rl.ctor’ by metis_tac [] >>
  rpt gen_tac >> rpt (disch_then assume_tac) >>
  ‘CL_Verify_denote (FST mpC) envC phi 0
     (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) = SOME TVa’ by
    (qpat_x_assum ‘!x ci us tv. CL_Env_findQ envC x = SOME ci /\ _ /\ _ ==> _’
       (qspecl_then [‘n’,‘CL_ConstantInfo_recInfo cv mI rP isK rules’,‘us’,‘TVa’] mp_tac) >>
     simp [CL_ConstantInfo_toConstantVal_def]) >>
  ‘CL_Verify_denote (FST mpC) envC phi 0
     (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type) = SOME TVja’ by
    (qpat_x_assum ‘!x ci us tv. CL_Env_findQ envC x = SOME ci /\ _ /\ _ ==> _’
       (qspecl_then [‘rl.ctor’,‘CL_ConstantInfo_ctorInfo cvj cnP cnF iT’,‘usj’,‘TVja’] mp_tac) >>
     simp [CL_ConstantInfo_toConstantVal_def]) >>
  qpat_x_assum ‘acv rl.ctor = FST mpC rl.ctor’
    (fn h => RULE_ASSUM_TAC (REWRITE_RULE [h]) >> REWRITE_TAC [h]) >>
  qpat_x_assum ‘!cvj cnP cnF iT. CL_Env_findQ envC rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) ==> _’
    (fn law =>
       qpat_x_assum ‘CL_Env_findQ envC rl.ctor = SOME _’
         (fn h => mp_tac (Q.SPECL [‘usj’,‘rho’,‘xs’,‘ys’,‘TVa’,‘TVja’,‘restR’,‘restC’]
                            (MATCH_MP (Q.SPECL [‘cvj’,‘cnP’,‘cnF’,‘iT’] law) h)))) >>
  fs []
QED
