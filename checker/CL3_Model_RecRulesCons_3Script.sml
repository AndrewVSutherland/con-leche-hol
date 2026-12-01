Theory CL3_Model_RecRulesCons_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_Laws CLT_Verify_Denote_OpenVars CLT_Verify_EnvWF
  CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CLT_Verify_Inductives_NestedRead CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_Semantics_WellDenoted CLT_Kernel_CoreDefs CL_Verify_InferLemmas_1 CL_Verify_EnvWF_1
  CLT_Kernel_Inductives_IotaEq CLT_Verify_Level CLT_Model_Currency CLT_Verify_Denote
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Install_1
  CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Model_Env_Laws_1 CL3_Verify_EnvWF_1
  CLT_Verify_EnvPreds CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_RecRulesCons_1 CL3_Model_RecRulesCons_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem recFit_type_back[local]:
  !L env m env' m2 phi n ci us ta.
    CL_EnvWF env /\ CL_Model_ConstType L env m phi /\
    CL_Model_ModelExt L env m env' m2 /\
    CL_Env_findQ env n = SOME ci /\
    LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams /\
    CL_Verify_denote m2 env' phi 0
      (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
        (CL_ConstantInfo_toConstantVal ci).type) = SOME ta ==>
    CL_Verify_denote m env phi 0
      (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
        (CL_ConstantInfo_toConstantVal ci).type) = SOME ta
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `CL_Model_ConstType _ _ _ _`
    (mp_tac o Q.SPECL [`0`,`n`,`ci`,`us`] o REWRITE_RULE [CL_Model_ConstType_def]) >>
  impl_tac >- simp[] >> impl_tac >- simp[] >>
  disch_then (qx_choose_then `tb` strip_assume_tac) >>
  `CL_Verify_ConstsBound env
    (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
        (CL_ConstantInfo_toConstantVal ci).type)` by
    metis_tac [CL_Model_constsBound_instType, CL_Env_findQ_mem] >>
  `CL_Verify_denote m2 env' phi 0
      (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
        (CL_ConstantInfo_toConstantVal ci).type) = SOME tb` by
    (qpat_x_assum `CL_Model_ModelExt _ _ _ _ _`
      (mp_tac o List.last o CONJUNCTS o REWRITE_RULE [CL_Model_ModelExt_def]) >>
     disch_then irule >> simp[]) >>
  gvs[]
QED

Theorem recFit_pin_bound[local]:
  !env n (cv:CL_ConstantVal) mI rP isK rules (rl:CL_RecRule) lvls pins i us.
    CL_EnvWF env /\ CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
    MEM rl rules /\ rl.fire = CL_RecRuleFire_nested lvls pins ==>
    CL_Verify_ConstsBound env
      (CL_Verify_openRev 0 rP
        (CL_Expr_instantiateLevelParams cv.levelParams us
          (CL_List_getD pins i CL_instInhabitedExpr)))
Proof
  rpt gen_tac >> strip_tac >>
  irule CL_Model_constsBound_openRev >> irule CL_Verify_constsBound_of_constsResolve >>
  simp[CL_Expr_constsResolve_instantiateLevelParams] >>
  Cases_on `i < LENGTH pins` >>
  simp[CL_List_getD_def,CL_Option_getD_def,oEL_THM,CL_instInhabitedExpr_def,CL_Expr_constsResolve_def] >>
  `CL_ConstWF env (CL_ConstantInfo_recInfo cv mI rP isK rules)` by
    metis_tac [CL_EnvWF_def, CL_Env_findQ_mem] >>
  `CL_NestedRead (CL_Expr_constsResolve env) cv.levelParams cv.type mI rP
     (LENGTH pins) lvls pins` by
    (fs[CL_ConstWF_def] >> metis_tac[]) >>
  `MEM (EL i pins) pins` by simp[EL_MEM] >>
  fs[CL_NestedRead_def] >> metis_tac[]
QED

(* Lean: ConLeche.Model.recRuleFit_ext  Model_RecRulesCons.lean:238 *)
Theorem CL_Model_recRuleFit_ext:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (isK:bool) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(env':CL_Env) (m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L env' m2 ==>
          CL_Model_ModelExt L env (FST mp) env' m2 ==>
          (!(phi:CL_Name -> num) (n:CL_Name) (cv:CL_ConstantVal) (mI:num) (rP:num) (rules:CL_RecRule list).
             CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
             (!(rl:CL_RecRule).
                MEM rl rules ==>
                CL_Model_RecRuleFit L env (FST mp) phi cv mI rP rl ==>
                CL_Model_RecRuleFit L env' m2 phi cv mI rP rl))))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  `CL_RecCtorsStored env /\ CL_EnvWF env` by fs[CL_Model_EnvModel_def] >>
  `IS_SOME (CL_Env_findQ env rl.ctor)` by (fs[CL_RecCtorsStored_def] >> metis_tac[optionTheory.IS_SOME_EXISTS]) >>
  `CL_Model_ConstType L env (FST mp) phi` by metis_tac[CL_Model_EnvModelM_constType] >>
  qpat_assum `CL_Model_ModelExt _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_ModelExt_def]) >>
  `CL_Env_findQ env' rl.ctor = CL_Env_findQ env rl.ctor /\ m2 rl.ctor = FST mp rl.ctor` by metis_tac[] >>
  qpat_x_assum `CL_Model_RecRuleFit _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_RecRuleFit_def]) >>
  simp[CL_Model_RecRuleFit_def] >> conj_tac >- metis_tac[CL_Model_RecRuleLevels_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Verify_denote (FST mp) env phi 0
      (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) = SOME TVa` by
    (qspecl_then [`L`,`env`,`FST mp`,`env'`,`m2`,`phi`,`n`,
       `CL_ConstantInfo_recInfo cv mI rP isK rules`,`us`,`TVa`] mp_tac recFit_type_back >>
     simp[CL_ConstantInfo_toConstantVal_def]) >>
  `CL_Verify_denote (FST mp) env phi 0
      (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type) = SOME TVja` by
    (qspecl_then [`L`,`env`,`FST mp`,`env'`,`m2`,`phi`,`rl.ctor`,
       `CL_ConstantInfo_ctorInfo cvj cnP cnF iT`,`usj`,`TVja`] mp_tac recFit_type_back >>
     simp[CL_ConstantInfo_toConstantVal_def]) >>
  `CL_Model_RuleParamsRead L env (FST mp) phi cv rP cnP us rl rho xs ps` by
    (qpat_x_assum `CL_Model_RuleParamsRead _ env' _ _ _ _ _ _ _ _ _ _`
       mp_tac >> simp[CL_Model_RuleParamsRead_def] >>
     Cases_on `rl.fire` >> simp[] >> rpt strip_tac >>
     first_x_assum (qspecl_then [`i`] mp_tac) >> simp[] >>
     disch_then irule >>
     first_x_assum irule >> metis_tac[recFit_pin_bound]) >>
  qpat_x_assum `!us. LENGTH us = LENGTH cv.levelParams ==> _`
    (qspecl_then [`us`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qspec_then `TVa` mp_tac) >> impl_tac >- simp[] >>
  disch_then (qspecl_then [`cvj`,`cnP`,`cnF`,`iT`] mp_tac) >> impl_tac >- simp[] >>
  disch_then (qspec_then `usj` mp_tac) >> impl_tac >- simp[] >> impl_tac >- simp[] >>
  disch_then (qspec_then `TVja` mp_tac) >> impl_tac >- simp[] >>
  disch_then (qspecl_then [`rho`,`xs`,`ps`,`mid`] mp_tac) >> simp[]
QED
