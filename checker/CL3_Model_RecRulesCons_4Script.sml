Theory CL3_Model_RecRulesCons_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Verify_Denote_OpenVars CLT_Kernel_Expr CLT_SetTheory_Derive_Pt CLT_Kernel_Name
  CLT_Verify_Inductives_NestedRead CLT_Semantics_Interp CLT_Model_Env_Laws CLT_Semantics_WellDenoted
  CLT_Kernel_CoreDefs CLT_Kernel_ExprOps CLT_Kernel_Level CL_Verify_InferLemmas_1 CLT_SetTheory_Core
  CL_Verify_EnvWF_1 CLT_Model_Env_EnvModel CLT_Verify_EnvWF CLT_Verify_Level CLT_Model_Currency
  CLT_Verify_Denote CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4
  CL3_Model_Install_5 CL3_Model_Install_6 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_RecRulesCons_1 CL3_Model_RecRulesCons_2
  CL3_Model_RecRulesCons_3 CLT_Verify_EnvPreds
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* A stored declaration has a prefix type reading; agreement transports it,
   so any supplied extension reading is that same term. *)
Theorem stored_type_read_back:
  !L env m phi env' m2 n ci us d.
  CL_EnvWF env /\ CL_Model_ConstType L env m phi /\
  CL_Model_ModelExt L env m env' m2 /\ CL_Env_findQ env n = SOME ci /\
  LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams ==>
  !ta. CL_Verify_denote m2 env' phi d
         (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
            (CL_ConstantInfo_toConstantVal ci).type) = SOME ta ==>
       CL_Verify_denote m env phi d
         (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
            (CL_ConstantInfo_toConstantVal ci).type) = SOME ta
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> disch_tac >>
  `MEM ci env.consts` by metis_tac [CL_Env_findQ_mem] >>
  `CL_Verify_ConstsBound env
      (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
         (CL_ConstantInfo_toConstantVal ci).type)` by
    metis_tac [CL_Model_constsBound_instType] >>
  qpat_x_assum `CL_Model_ConstType _ _ _ _` mp_tac >>
  simp [CL_Model_ConstType_def] >>
  disch_then (qspecl_then [`d`, `n`, `ci`, `us`] mp_tac) >>
  asm_rewrite_tac [] >> strip_tac >>
  qpat_x_assum `CL_Model_ModelExt _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_ModelExt_def]) >>
  qpat_x_assum `!psi d e ea. _` (qspecl_then [`phi`,`d`,
    `CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
       (CL_ConstantInfo_toConstantVal ci).type`, `ta'`] mp_tac) >>
  simp []
QED

(* Lean: ConLeche.Model.recRuleLaw_ext  Model_RecRulesCons.lean:284 *)
Theorem CL_Model_recRuleLaw_ext:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (isK:bool) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(env':CL_Env) (m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L env' m2 ==>
          CL_Model_ModelExt L env (FST mp) env' m2 ==>
          (!(phi:CL_Name -> num) (n:CL_Name) (cv:CL_ConstantVal) (mI:num) (rP:num) (rules:CL_RecRule list).
             CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
             (!(rl:CL_RecRule). MEM rl rules ==> CL_Model_RecRuleLaw L env' m2 phi n cv mI rP isK rl))))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> ntac 2 disch_tac >> rpt gen_tac >> disch_tac >>
  gen_tac >> disch_tac >>
  `CL_Model_RecRules L env (FST mp) phi` by
    fs [CL_Model_EnvModelM_def] >>
  `CL_Model_RecRuleLaw L env (FST mp) phi n cv mI rP isK rl` by
    (qpat_x_assum `CL_Model_RecRules _ _ _ _` mp_tac >>
     simp [CL_Model_RecRules_def] >> disch_then drule >>
     disch_then drule >> simp []) >>
  `CL_Model_RecRuleExtra L env' m2 phi n cv mI rP isK rl` by
    metis_tac [CL_Model_recRuleExtra_ext] >>
  `CL_EnvWF env /\ CL_RecCtorsStored env` by fs [CL_Model_EnvModel_def] >>
  `CL_Model_ConstType L env (FST mp) phi` by metis_tac [CL_Model_EnvModelM_constType] >>
  qpat_x_assum `CL_Model_RecRuleLaw _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_RecRuleLaw_def]) >>
  `CL_Model_RecRuleFit L env' m2 phi cv mI rP rl` by
    metis_tac [CL_Model_recRuleFit_ext] >>
  asm_rewrite_tac [CL_Model_RecRuleLaw_def] >>
  gen_tac >> disch_tac >>
  qpat_x_assum `!us. LENGTH us = _ ==> _` (drule_then strip_assume_tac) >>
  `CL_ConstWF env (CL_ConstantInfo_recInfo cv mI rP isK rules)` by
    metis_tac [CL_EnvWF_def, CL_Env_findQ_mem] >>
  qpat_x_assum `CL_ConstWF _ _` (strip_assume_tac o REWRITE_RULE [CL_ConstWF_def]) >>
  qpat_x_assum `!cv mI rP isK rules. _` (qspecl_then [`cv`,`mI`,`rP`,`isK`,`rules`] mp_tac) >>
  simp [] >> disch_then (drule_then strip_assume_tac) >>
  `IS_SOME (CL_Env_findQ env rl.ctor)` by
    metis_tac [CL_RecCtorsStored_def, optionTheory.IS_SOME_DEF] >>
  qpat_x_assum `CL_Model_ModelExt _ _ _ _ _` (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [CL_Model_ModelExt_def] th)) >>
  qexists_tac `Ra` >> asm_rewrite_tac [] >> rpt conj_tac
  >- (first_x_assum irule >>
      simp [CL_Verify_constsBound_of_constsResolve, CL_Expr_constsResolve_instantiateLevelParams])
  >- (rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
      qpat_x_assum `!lvls pins. _ ==> !i. _` (drule_then (drule_then strip_assume_tac)) >>
      qpat_x_assum `!lvls pins. _ ==> CL_NestedRead _ _ _ _ _ _ _ _`
        (drule_then (strip_assume_tac o REWRITE_RULE [CL_NestedRead_def])) >>
      `CL_Expr_constsResolve env (CL_List_getD pins i CL_instInhabitedExpr)` by
        (qpat_x_assum `!pin. MEM pin pins ==> _` (mp_tac o Q.SPEC `CL_List_getD pins i CL_instInhabitedExpr`) >>
         simp [CL_getD_mem]) >>
      qexists_tac `vpa` >> conj_tac
      >- (first_x_assum irule >>
          simp [CL_Model_constsBound_openRev, CL_Verify_constsBound_of_constsResolve,
                CL_Expr_constsResolve_instantiateLevelParams]) >>
      rpt gen_tac >> rpt disch_tac >>
      qpat_x_assum `!rho zs TVa restR. _` (qspecl_then [`rho`,`zs`,`TVa`,`restR`] mp_tac) >>
      asm_rewrite_tac [] >>
      Q.ISPECL_THEN [`L`,`env`,`FST mp`,`phi`,`env'`,`m2`,`n`,
                      `CL_ConstantInfo_recInfo cv mI rP isK rules`,`us`,`0`]
        mp_tac stored_type_read_back >>
      simp [CL_ConstantInfo_toConstantVal_def]) >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >> rpt disch_tac >>
  `CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT)` by
    (qpat_x_assum `!n. IS_SOME (CL_Env_findQ env n) ==> CL_Env_findQ env' n = _`
       (drule_then (mp_tac o SYM)) >> simp []) >>
  `m2 rl.ctor = FST mp rl.ctor` by metis_tac [] >>
  `m2 n = FST mp n` by metis_tac [optionTheory.IS_SOME_DEF] >>
  `CL_Verify_denote (FST mp) env phi 0
      (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) = SOME TVa` by
    (Q.ISPECL_THEN [`L`,`env`,`FST mp`,`phi`,`env'`,`m2`,`n`,
                      `CL_ConstantInfo_recInfo cv mI rP isK rules`,`us`,`0`]
        mp_tac stored_type_read_back >>
     simp [CL_ConstantInfo_toConstantVal_def]) >>
  `CL_Verify_denote (FST mp) env phi 0
      (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type) = SOME TVja` by
    (Q.ISPECL_THEN [`L`,`env`,`FST mp`,`phi`,`env'`,`m2`,`rl.ctor`,
                       `CL_ConstantInfo_ctorInfo cvj cnP cnF iT`,`usj`,`0`]
       mp_tac stored_type_read_back >>
     simp [CL_ConstantInfo_toConstantVal_def]) >>
  qpat_x_assum `!cvj cnP cnF iT. _` (drule_then (qspecl_then
     [`usj`,`rho`,`xs`,`ys`,`TVa`,`TVja`,`restR`,`restC`] mp_tac)) >>
  fs []
QED
