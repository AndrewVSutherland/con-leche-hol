Theory CL3_Model_RecRulesCons_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Model_Env_Laws CLT_Kernel_Env CLT_Term_Syntax CLT_Verify_Denote_OpenVars CLT_Kernel_Expr
  CLT_SetTheory_Derive_Pt CLT_Verify_EnvPreds CLT_Prelude CL_Model_Env_Laws_1 CLT_Kernel_Name CLT_Verify_Inductives_NestedRead
  CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_Kernel_CoreDefs CLT_Kernel_ExprOps CLT_Kernel_Level
  CL_Verify_InferLemmas_1 CLT_SetTheory_Core CL_Verify_EnvWF_1 CLT_Model_Env_EnvModel CLT_Verify_EnvWF
  CLT_Verify_Level CLT_Model_Currency CLT_Verify_Denote CL3_Model_Install_1 CL3_Model_Install_2
  CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Model_Env_Laws_1 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_RecRulesCons_1
Libs intLib wordsLib markerLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem stored_type_denote_ext[local]:
  CL_EnvWF env /\ CL_Model_ConstType L env m phi /\
  CL_Model_ModelExt L env m env' m' /\ CL_Env_findQ env n = SOME ci ==>
  !us t.
    LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams ==>
    (CL_Verify_denote m' env' phi 0
       (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
          (CL_ConstantInfo_toConstantVal ci).type) = SOME t <=>
     CL_Verify_denote m env phi 0
       (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
          (CL_ConstantInfo_toConstantVal ci).type) = SOME t)
Proof
  strip_tac >> rpt gen_tac >> disch_tac >>
  `MEM ci env.consts` by metis_tac [CL_Env_findQ_mem] >>
  qabbrev_tac `e = CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams us
          (CL_ConstantInfo_toConstantVal ci).type` >>
  `CL_Verify_ConstsBound env e` by
    (unabbrev_all_tac >> metis_tac [CL_Model_constsBound_instType]) >>
  `?ta. CL_Verify_denote m env phi 0 e = SOME ta` by
    (unabbrev_all_tac >> fs [CL_Model_ConstType_def] >>
     first_x_assum (qspecl_then [`0`,`n`,`ci`,`us`] mp_tac) >> asm_simp_tac (srw_ss ()) [] >> metis_tac []) >>
  `CL_Verify_denote m' env' phi 0 e = SOME ta` by
    (fs [CL_Model_ModelExt_def] >> metis_tac []) >> asm_simp_tac (srw_ss ()) []
QED

Theorem stored_ctor_famNZ_ext[local]:
  CL_SetTheory L /\ CL_EnvWF env /\ CL_Model_ModelExt L env m env' m' /\
  CL_Env_findQ env n = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) ==>
  !phi lvs. CL_Model_FamNZ L m' env' phi cvj lvs ==> CL_Model_FamNZ L m env phi cvj lvs
Proof
  strip_tac >> rpt gen_tac >> disch_tac >>
  `CL_ConstWF env (CL_ConstantInfo_ctorInfo cvj cnP cnF iT)` by
    metis_tac [CL_EnvWF_def, CL_Env_findQ_mem] >>
  `CL_Expr_constsResolve env cvj.type` by
    fs [CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def] >>
  `CL_Model_ctorTypeFamily (CL_Env_findQ env') cvj = CL_Model_ctorTypeFamily (CL_Env_findQ env) cvj` by
    (irule CL_Model_ctorFamily_of_agree >> fs [CL_Model_ModelExt_def] >>
     metis_tac [CL_Expr_findQ_isSome_of_piResult_getAppFn_const]) >>
  qsuff_tac `!cvT caps ta.
      CL_Model_ctorTypeFamily (CL_Env_findQ env) cvj = SOME (cvT,caps) ==>
      CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cvT.levelParams lvs cvT.type) = SOME ta ==>
      CL_Verify_denote m' env' phi 0 (CL_Expr_instantiateLevelParams cvT.levelParams lvs cvT.type) = SOME ta`
  >- metis_tac [CL_Model_FamNZ_congr] >>
  rpt strip_tac >>
  drule CL_Model_ctorFamily_find >> strip_tac >>
  `MEM (CL_ConstantInfo_indInfo cvT caps) env.consts` by metis_tac [CL_Env_findQ_mem] >>
  `CL_Verify_ConstsBound env (CL_Expr_instantiateLevelParams cvT.levelParams lvs cvT.type)` by
    (drule_all CL_Model_constsBound_instType >> simp [CL_ConstantInfo_toConstantVal_def]) >>
  fs [CL_Model_ModelExt_def] >> metis_tac []
QED

fun stored_type lookup =
  qpat_x_assum `CL_EnvWF env` (fn wf =>
  qpat_x_assum `CL_Model_ConstType L env (FST mp) phi` (fn ty =>
  qpat_x_assum `CL_Model_ModelExt L env (FST mp) env' m2` (fn ext =>
  qpat_x_assum lookup (fn hit =>
    mp_tac (MATCH_MP stored_type_denote_ext (LIST_CONJ [wf,ty,ext,hit]))))));

(* Lean: ConLeche.Model.recRuleExtra_ext  Model_RecRulesCons.lean:94 *)
Theorem CL_Model_recRuleExtra_ext:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (isK:bool) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(env':CL_Env) (m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L env' m2 ==>
          CL_Model_ModelExt L env (FST mp) env' m2 ==>
          (!(phi:CL_Name -> num) (n:CL_Name) (cv:CL_ConstantVal) (mI:num) (rP:num) (rules:CL_RecRule list).
             CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
             (!(rl:CL_RecRule). MEM rl rules ==> CL_Model_RecRuleExtra L env' m2 phi n cv mI rP isK rl))))
Proof
  rpt strip_tac >>
  `CL_EnvWF env /\ CL_RecCtorsStored env` by fs [CL_Model_EnvModel_def] >>
  `CL_Model_ConstType L env (FST mp) phi` by metis_tac [CL_Model_EnvModelM_constType] >>
  `CL_Model_RecRules L env (FST mp) phi` by fs [CL_Model_EnvModelM_def] >>
  `CL_Model_RecRuleLaw L env (FST mp) phi n cv mI rP isK rl` by
    fs [CL_Model_RecRules_def] >>
  `(?cvj cnP cnF iT. CL_Env_findQ env (rl:CL_RecRule).ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT))` by
    metis_tac [CL_RecCtorsStored_def] >>
  `CL_ConstWF env (CL_ConstantInfo_recInfo cv mI rP isK rules)` by
    metis_tac [CL_EnvWF_def, CL_Env_findQ_mem] >>
  `CL_Expr_constsResolve env rl.rhs /\
   (!lvls pins. rl.fire = CL_RecRuleFire_nested lvls pins ==>
      CL_NestedRead (CL_Expr_constsResolve env) cv.levelParams cv.type mI rP (LENGTH pins) lvls pins)` by
    (qpat_x_assum `CL_ConstWF _ _` mp_tac >> simp [CL_ConstWF_def] >> metis_tac []) >>
  `m2 n = FST mp n /\ m2 (rl:CL_RecRule).ctor = FST mp (rl:CL_RecRule).ctor` by
    (fs [CL_Model_ModelExt_def] >> metis_tac [optionTheory.IS_SOME_DEF]) >>
  `CL_Model_RecRuleExtra L env (FST mp) phi n cv mI rP isK rl` by
    fs [CL_Model_RecRuleLaw_def] >>
  rewrite_tac [CL_Model_RecRuleExtra_def] >> rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  `CL_Verify_denote (FST mp) env phi 0
      (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) = SOME TVa` by
    (stored_type `CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules)` >>
     simp [CL_ConstantInfo_toConstantVal_def] >> metis_tac []) >>
  `CL_Verify_ConstsBound env (CL_Expr_instantiateLevelParams cv.levelParams us rl.rhs)` by
    asm_simp_tac (srw_ss ()) [CL_Verify_constsBound_of_constsResolve, CL_Expr_constsResolve_instantiateLevelParams] >>
  `!lvls pins i. rl.fire = CL_RecRuleFire_nested lvls pins ==>
     CL_Verify_ConstsBound env (CL_Verify_openRev 0 rP
        (CL_Expr_instantiateLevelParams cv.levelParams us (CL_List_getD pins i CL_instInhabitedExpr)))` by
    (rpt strip_tac >> irule CL_Model_constsBound_openRev >>
     irule CL_Verify_constsBound_of_constsResolve >>
     simp [CL_Expr_constsResolve_instantiateLevelParams] >>
     Cases_on `i < LENGTH pins` >-
       (`MEM (CL_List_getD pins i CL_instInhabitedExpr) pins` by metis_tac [CL_getD_mem] >>
        qpat_x_assum `!lvls pins. _ ==> CL_NestedRead _ _ _ _ _ _ _ _`
          (qspecl_then [`lvls`,`pins`] mp_tac) >>
        asm_simp_tac (srw_ss ()) [CL_NestedRead_def] >> metis_tac []) >>
     asm_simp_tac (srw_ss ()) [CL_List_getD_def, oEL_THM, CL_Option_getD_def, CL_instInhabitedExpr_def,
           CL_Expr_constsResolve_def]) >>
  qpat_x_assum `CL_Model_RecRuleExtra _ _ _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac [CL_Model_RecRuleExtra_def] >>
  disch_then (qspec_then `us` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `TVa` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (CONJUNCTS_THEN2 (markerLib.ASSUME_NAMED_TAC "K") (markerLib.ASSUME_NAMED_TAC "ctor")) >>
  conj_tac
  >- (disch_tac >> markerLib.LABEL_ASSUM "K" mp_tac >> asm_rewrite_tac [] >>
      disch_then strip_assume_tac >> conj_tac >- first_assum ACCEPT_TAC >>
      rpt gen_tac >> disch_tac >>
      `CL_Verify_denote (FST mp) env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us rl.rhs) = SOME Ra` by
        (qpat_x_assum `CL_Model_RecRuleLaw _ _ _ _ _ _ _ _ _ _`
           (mp_tac o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [CL_Model_RecRuleLaw_def]) >>
         disch_then (qspec_then `us` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
         strip_tac >>
         `CL_Verify_denote m2 env' phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us rl.rhs) = SOME Ra'` by
           (fs [CL_Model_ModelExt_def] >> metis_tac []) >> fs []) >>
      asm_rewrite_tac [] >>
      qpat_x_assum `!Ra. CL_Verify_denote (FST mp) _ _ _ _ = SOME Ra ==> _`
         (qspec_then `Ra` mp_tac) >> asm_simp_tac (srw_ss ()) []) >>
  MAP_EVERY Q.X_GEN_TAC [`cvX`,`cnPX`,`cnFX`,`iTX`] >> disch_tac >>
  `CL_Env_findQ env (rl:CL_RecRule).ctor = SOME (CL_ConstantInfo_ctorInfo cvX cnPX cnFX iTX)` by
     (qpat_x_assum `CL_Model_ModelExt L env (FST mp) env' m2`
         (mp_tac o Q.SPEC `(rl:CL_RecRule).ctor` o CONJUNCT1 o REWRITE_RULE [CL_Model_ModelExt_def]) >>
      fs []) >>
  `!usj t. LENGTH usj = LENGTH cvX.levelParams ==>
     (CL_Verify_denote m2 env' phi 0 (CL_Expr_instantiateLevelParams cvX.levelParams usj cvX.type) = SOME t <=>
      CL_Verify_denote (FST mp) env phi 0 (CL_Expr_instantiateLevelParams cvX.levelParams usj cvX.type) = SOME t)` by
    (stored_type `CL_Env_findQ env (rl:CL_RecRule).ctor = SOME (CL_ConstantInfo_ctorInfo cvX cnPX cnFX iTX)` >>
     simp [CL_ConstantInfo_toConstantVal_def]) >>
  `!usj t. CL_Verify_denote (FST mp) env phi 0 (CL_Expr_instantiateLevelParams cvX.levelParams usj cvX.type) = SOME t ==>
           CL_Verify_denote m2 env' phi 0 (CL_Expr_instantiateLevelParams cvX.levelParams usj cvX.type) = SOME t` by
    (rpt strip_tac >>
     `MEM (CL_ConstantInfo_ctorInfo cvX cnPX cnFX iTX) env.consts` by metis_tac [CL_Env_findQ_mem] >>
     `CL_Verify_ConstsBound env (CL_Expr_instantiateLevelParams cvX.levelParams usj cvX.type)` by
       (drule_all CL_Model_constsBound_instType >> simp [CL_ConstantInfo_toConstantVal_def]) >>
     fs [CL_Model_ModelExt_def] >> metis_tac []) >>
  `!lvs. CL_Model_FamNZ L m2 env' phi cvX lvs ==> CL_Model_FamNZ L (FST mp) env phi cvX lvs` by
    (rpt strip_tac >> irule stored_ctor_famNZ_ext >>
     metis_tac []) >>
  qpat_x_assum `m2 (rl:CL_RecRule).ctor = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> REWRITE_TAC [th]) >>
  markerLib.LABEL_ASSUM "ctor" (qspecl_then [`cvX`,`cnPX`,`cnFX`,`iTX`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (CONJUNCTS_THEN2 assume_tac (markerLib.ASSUME_NAMED_TAC "nk")) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  disch_tac >>
  markerLib.LABEL_ASSUM "nk" mp_tac >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (CONJUNCTS_THEN2 (markerLib.ASSUME_NAMED_TAC "S") (CONJUNCTS_THEN2 (markerLib.ASSUME_NAMED_TAC "T") (markerLib.ASSUME_NAMED_TAC "PU"))) >>
  conj_tac >- (disch_tac >> markerLib.LABEL_ASSUM "S" mp_tac >> impl_tac >- metis_tac [] >> disch_then ACCEPT_TAC) >>
  conj_tac
  >- (rpt strip_tac >>
      markerLib.LABEL_ASSUM "T" mp_tac >> impl_tac >- metis_tac [] >>
      disch_then (qspec_then `usj` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspec_then `TVja` mp_tac) >> impl_tac >- metis_tac [] >>
      disch_then (qspecl_then [`rho`,`xs`,`ys`,`restR`,`restC`] mp_tac) >>
      impl_tac >- (asm_rewrite_tac [] >> metis_tac []) >>
      asm_rewrite_tac [] >> strip_tac >>
      qexistsl_tac [`usj'`,`ys'`,`TVja'`,`restC'`] >>
      asm_rewrite_tac [] >> metis_tac []) >>
  rpt gen_tac >> disch_tac >> disch_tac >> gen_tac >> disch_tac >>
  markerLib.LABEL_ASSUM "PU" (qspec_then `usj` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `TVja` mp_tac) >>
  impl_tac >- metis_tac [] >>
  disch_then (CONJUNCTS_THEN2 (markerLib.ASSUME_NAMED_TAC "P") (markerLib.ASSUME_NAMED_TAC "U")) >>
  asm_rewrite_tac [] >> conj_tac
  >- (markerLib.LABEL_ASSUM "P" mp_tac >> simp []) >>
  rpt strip_tac >>
  markerLib.LABEL_ASSUM "U" (qspecl_then [`rho`,`xs`,`ys`,`restR`,`restC`] mp_tac) >>
  asm_rewrite_tac [] >>
  impl_tac >- (rpt strip_tac >> fs [CL_Model_ModelExt_def] >> metis_tac []) >>
  simp [] >>
  impl_tac >- (rpt strip_tac >> fs [CL_Model_ModelExt_def] >> metis_tac []) >>
  simp []
QED
