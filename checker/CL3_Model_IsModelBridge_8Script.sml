Theory CL3_Model_IsModelBridge_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_IsModel CLT3_Kernel_Inductives_IotaRead
  CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name
  CLT_SetModel_Ops CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Univ CLT_Verify_Level CLT3_Kernel_Basis CLT3_Kernel_Env
  CLT3_Kernel_Inductives_IotaEq CLT_Kernel_ExprOps CLT_Model_Env_EnvModel CLT_Term_Syntax CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Model_Env_Laws CLT_Verify_Denote_OpenVars
  CLT_Verify_Inductives_NestedRead CLT_Semantics_Interp CLT_Semantics_WellDenoted CL_Verify_InstLevels_1
  CL_Verify_EnvWF_1 CLT_Kernel_Inductives_IotaEq CLT_Verify_EnvWF CLT_Verify_Denote CL3_Denotes_1
  CL3_Model_RuleEqsSound_1 CL3_Model_RuleEqsSound_2 CL3_Model_RuleEqsSound_3 CL3_Model_RuleEqsSound_4
  CL3_Model_RuleEqsSound_5 CL3_Model_RuleEqsSound_6 CL3_Verify_Resolves_1 CL3_Verify_Resolves_2
  CL3_Verify_Resolves_3 CL3_Kernel_Inductives_IotaRead_1 CL3_Model_Denotes_1 CL3_Model_Denotes_2
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_IsModelRecords_1 CL3_Verify_IsModelRecords_2 CL3_Verify_IsModelRecords_3
  CL3_Verify_Inductives_IotaRead_1 CL3_Verify_Inductives_IotaRead_2 CL3_Verify_Inductives_IotaRead_3
  CL3_SetTheory_Derive_Pt_1 CL3_Model_IsModelBridge_1 CL3_Model_IsModelBridge_2 CL3_Model_IsModelBridge_3
  CL3_Model_IsModelBridge_4 CL3_Model_IsModelBridge_5 CL3_Model_IsModelBridge_6 CL3_Model_IsModelBridge_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality bridge8_filterMap_mem:
  !xs f a b. MEM a xs /\ f a = SOME b ==> MEM b (CL_List_filterMap f xs)
Proof
  Induct >- simp [] >> rpt gen_tac >>
  rename1 `MEM a (h::xs)` >> Cases_on `f h` >>
  simp [CL_List_filterMap_def] >> rpt strip_tac >> gvs [] >>
  first_x_assum (qspecl_then [`f`,`a`,`b`] mp_tac) >> simp []
QED

Triviality bridge8_frame_pre:
  CL_iotaFrame cv mI rP = SOME (pre,doms,body,u) ==>
  ?rest. CL_Expr_stripPis rP cv.type = SOME (pre,rest)
Proof
  simp [CL_iotaFrame_def] >> BasicProvers.TOP_CASE_TAC >> simp [] >>
  PairCases_on `x` >> simp [] >> BasicProvers.TOP_CASE_TAC >> simp [] >>
  PairCases_on `x` >> simp [] >> BasicProvers.TOP_CASE_TAC >> simp []
QED

Triviality bridge8_eq_tele_inj:
  FOLDR CL_Expr_forallE
    (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs) ds =
  FOLDR CL_Expr_forallE
    (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u']) ty') lhs') rhs') ds' ==>
  ds = ds' /\ u = u' /\ ty = ty' /\ lhs = lhs' /\ rhs = rhs'
Proof
  strip_tac >> drule CL_foldr_forallE_app_inj >> simp [CL_Expr_11]
QED

Triviality bridge8_types_resolve:
  CL_Model_EnvModel L env acval /\ CL_Model_EnvModelM L env acval blocks ==>
  !ci. MEM ci env.consts ==> CL_Expr_Resolves env (CL_ConstantInfo_toConstantVal ci).type
Proof
  strip_tac >> rpt strip_tac >>
  `CL_ConstWF env ci` by fs [CL_Model_EnvModel_def, CL_EnvWF_def] >>
  fs [CL_ConstWF_def, CL_Model_EnvModelM_def] >>
  first_x_assum (qspecl_then [`ci`] mp_tac) >> simp [] >>
  disch_then (qspec_then `\_. 0` strip_assume_tac) >>
  metis_tac [CL_resolves_of_denote_closed]
QED

Triviality bridge8_rec_laws:
  CL_Model_EnvModelM L env acval blocks ==>
  !phi n cv mI rP isK rules.
    CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
    !rl. MEM rl rules ==> CL_Model_RecRuleLaw L env acval phi n cv mI rP isK rl
Proof
  simp [CL_Model_EnvModelM_def, CL_Model_RecRules_def]
QED

Triviality bridge8_rhs_resolves:
  CL_Model_RecRuleLaw L env acval phi n cv mI rP isK rl /\
  ~CL_Expr_hasFvar rl.rhs /\ CL_Expr_looseBVarsBounded 0 rl.rhs ==>
  CL_Expr_Resolves env rl.rhs
Proof
  strip_tac >>
  qpat_x_assum `CL_Model_RecRuleLaw _ _ _ _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [CL_Model_RecRuleLaw_def]) >>
  disch_then (qspec_then `MAP CL_Level_param cv.levelParams` mp_tac) >>
  simp [] >> strip_tac >>
  `CL_Expr_Resolves env (CL_Expr_instantiateLevelParams cv.levelParams
     (MAP CL_Level_param cv.levelParams) rl.rhs)` by
    (irule CL_resolves_of_denote_closed >>
     simp [CL_Expr_hasFvar_instantiateLevelParams, CL_Expr_looseBVarsBounded_instantiateLevelParams] >>
     metis_tac []) >>
  fs [CL_Expr_resolves_instantiateLevelParams]
QED

Triviality bridge8_pins_resolve:
  CL_NestedRead resolves lps ty mI rP n lvls pins /\ CL_Expr_Resolves env ty ==>
  !q. MEM q pins ==> CL_Expr_Resolves env q
Proof
  rw [CL_NestedRead_def] >>
  drule_all CL_Expr_resolves_stripPis >> simp [CL_Expr_Resolves_def] >> strip_tac >>
  qpat_x_assum `CL_Expr_Resolves env dom` (mp_tac o MATCH_MP CL_Expr_resolves_getApp) >>
  strip_tac >>
  qpat_x_assum `!a. MEM a (CL_Expr_getAppArgs dom) ==> _`
    (qspec_then `CL_Expr_liftLooseBVars (mI-rP) 0 q` mp_tac) >>
  simp [CL_Expr_resolves_liftLooseBVars] >>
  fs [MEM_APPEND, MEM_MAP] >> metis_tac []
QED

(* Lean: ConLeche.iotaEqOf_holds  Model_IsModelBridge.lean:456 *)
Theorem CL_iotaEqOf_holds:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST m) /\ CL_Model_EnvModelM L env (FST m) (SND m) ==>
       (!(model:CL_Name -> num list -> 'V).
          CL_AgreesOn L model (CL_Model_cvalOf L (FST m)) env ==>
          CL_EqReads L model ==>
          (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
             CL_Env_findQ env cv.name = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
             (!(i:num) (rl:CL_RecRule).
                oEL i rules = SOME rl ==>
                CL_ruleReadsB (CL_Env_findQ env) cv mI rP i rl ==>
                (!(e':CL_Expr).
                   CL_iotaEqOf cv mI rP i rl = SOME e' ==>
                   (!(phi:CL_Name -> num). ?(x:'V). L.Mem x (CL_Expr_eval L model phi (CL_rho0 L) e')))))))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >> rpt strip_tac >>
  `MEM (CL_ConstantInfo_recInfo cv mI rP isK rules) env.consts` by
    metis_tac [CL_Env_findQ_mem] >>
  `MEM rl rules` by metis_tac [oEL_EQ_EL, MEM_EL] >>
  drule CL_ruleReadsB_inv >>
  disch_then (REPEAT_TCL CHOOSE_THEN (MAP_EVERY ASSUME_TAC o CONJUNCTS)) >>
  drule CL_iotaEqOf_inv >> strip_tac >> gvs [] >>
  drule_all CL_iotaEqAt_of >> strip_tac >>
  mp_tac (Q.SPECL [`cv`,`rP`,`mI-rP`,`pre`,`body`,`u`,`rl`,`p'`,`p`] CL_iotaEqMk_sides) >>
  simp [] >> strip_tac >> fs [] >>
  `!psi n cv0 m0 r0 k0 rs.
      CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv0 m0 r0 k0 rs) ==>
      !r. MEM r rs ==> CL_Model_RecRuleFit L env (FST m) psi cv0 m0 r0 r`
    by (rpt strip_tac >>
        drule bridge8_rec_laws >>
        disch_then (qspecl_then [`psi`,`n`,`cv0`,`m0`,`r0`,`k0`,`rs`] mp_tac) >>
        simp [] >> disch_then (qspec_then `r` mp_tac) >>
        simp [CL_Model_RecRuleLaw_def]) >>
  `MEM (FOLDR CL_Expr_forallE
    (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs)
    (pre ++ p.fieldDoms)) (CL_ruleEqs env)` by
    (simp [CL_ruleEqs_def,MEM_FLAT,MEM_MAP,PULL_EXISTS] >>
     qexists_tac `CL_ConstantInfo_recInfo cv mI rP isK rules` >>
     simp [CL_ConstantInfo_name_def,CL_ConstantInfo_toConstantVal_def] >>
     irule bridge8_filterMap_mem >> qexists_tac `rl` >> simp [CL_iotaEq_def]) >>
  `!ci. MEM ci env.consts ==> CL_Expr_Resolves env (CL_ConstantInfo_toConstantVal ci).type`
    by metis_tac [bridge8_types_resolve] >>
  `CL_Expr_Resolves env cv.type /\ CL_Expr_Resolves env cvj.type` by
    (conj_tac >> qpat_x_assum `!ci. MEM ci env.consts ==> _` mp_tac >-
      (disch_then (qspec_then `CL_ConstantInfo_recInfo cv mI rP isK rules` mp_tac) >>
       simp [CL_ConstantInfo_toConstantVal_def]) >>
     disch_then (qspec_then `CL_ConstantInfo_ctorInfo cvj cnP nF TT` mp_tac) >>
     simp [CL_ConstantInfo_toConstantVal_def] >> metis_tac [CL_Env_findQ_mem]) >>
  `CL_ConstWF env (CL_ConstantInfo_recInfo cv mI rP isK rules)` by
    fs [CL_Model_EnvModel_def, CL_EnvWF_def] >>
  qpat_x_assum `CL_ConstWF _ _`
    (mp_tac o last o CONJUNCTS o REWRITE_RULE [CL_ConstWF_def]) >>
  disch_then (qspecl_then [`cv`,`mI`,`rP`,`isK`,`rules`] mp_tac) >>
  simp [] >> disch_then (qspec_then `rl` mp_tac) >> simp [] >> strip_tac >>
  `CL_Model_RecRuleLaw L env (FST m) (\_. 0) cv.name cv mI rP isK rl` by
    (drule bridge8_rec_laws >>
     disch_then (qspecl_then [`\_. 0`,`cv.name`,`cv`,`mI`,`rP`,`isK`,`rules`] mp_tac) >> simp []) >>
  `CL_Expr_Resolves env rl.rhs` by metis_tac [bridge8_rhs_resolves] >>
  `!lvls pins. rl.fire = CL_RecRuleFire_nested lvls pins ==>
      !q. MEM q pins ==> CL_Expr_Resolves env q` by
    (rpt strip_tac >> fs [] >> metis_tac [bridge8_pins_resolve]) >>
  `LENGTH (CL_RecRule_ctorLevels rl cvj.levelParams) = LENGTH cvj.levelParams` by
    (qpat_x_assum `CL_Model_RecRuleLaw _ _ _ _ _ _ _ _ _ _` mp_tac >>
     simp [CL_Model_RecRuleLaw_def, CL_Model_RecRuleFit_def, CL_Model_RecRuleLevels_def,
           CL_ctorLevels_length] >> metis_tac []) >>
  mp_tac (Q.SPECL [`env`,`cvj`,`cnP`,`cv`,`mI`,`rP`,`rl`,
    `FOLDR CL_Expr_forallE
      (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs)
      (pre ++ p.fieldDoms)`] CL_iotaEqAt_parts
    ) >> simp [CL_ConstantInfo_toConstantVal_def] >>
  strip_tac >>
  drule_then (MAP_EVERY (SUBST_ALL_TAC o SYM) o CONJUNCTS) bridge8_eq_tele_inj >>
  first_assum (mp_tac o MATCH_MP CL_Model_ruleEq_sides) >>
  disch_then (qspecl_then [`env`,`m`] mp_tac) >>
  (impl_tac >- simp []) >> (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `FOLDR CL_Expr_forallE
      (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs)
      (pre ++ p.fieldDoms)` mp_tac) >> simp [] >> strip_tac >>
  drule_then (MAP_EVERY (SUBST_ALL_TAC o SYM) o CONJUNCTS) bridge8_eq_tele_inj >>
  `!d. MEM d p.fieldDoms ==> CL_Expr_Resolves env d` by fs [MEM_APPEND] >>
  `!d. MEM d p'.fieldDoms ==> CL_Expr_Resolves env d` by
    (TRY (qpat_x_assum `CL_listRel _ _ _ \/ _` strip_assume_tac) >>
     FIRST [
       mp_tac (Q.ISPECL [`CL_Expr_lvlEq`,`CL_Expr_Resolves env`,`CL_Expr_Resolves env`] CL_listRel_forall) >>
       (impl_tac >- metis_tac [CL_Expr_resolves_of_lvlEq]) >>
       disch_then (qspecl_then [`p'.fieldDoms`,`p.fieldDoms`] mp_tac) >> simp [] >> NO_TAC,
       mp_tac (Q.ISPECL [`CL_annEq (CL_Env_findQ env)`,`CL_Expr_Resolves env`,
         `CL_Expr_Resolves env`] CL_listRel_forall) >>
       (impl_tac >- metis_tac [CL_Expr_resolves_of_annEq]) >>
       disch_then (qspecl_then [`p'.fieldDoms`,`p.fieldDoms`] mp_tac) >> simp []]) >>
  `LENGTH p'.fieldDoms = LENGTH p.fieldDoms` by metis_tac [CL_listRel_length] >>
  drule_then strip_assume_tac bridge8_frame_pre >>
  `CL_CvalLocal (CL_Model_cvalOf L (FST m)) env` by metis_tac [CL_cvalLocal_ofEnvModelM] >>
  qexists_tac `CL_SetTheory_pt L` >>
  `L.Mem (CL_Expr_eval L model phi (CL_rho0 L)
    (FOLDR CL_Expr_forallE
     (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs)
     (pre ++ p'.fieldDoms))) (CL_SetTheory_univZero L) /\
     L.Mem (CL_SetTheory_pt L) (CL_Expr_eval L model phi (CL_rho0 L)
    (FOLDR CL_Expr_forallE
     (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs)
     (pre ++ p'.fieldDoms)))` suffices_by simp [] >>
  first_assum (mp_tac o MATCH_MP CL_eval_tele) >> disch_then (qspecl_then [`CL_Model_cvalOf L (FST m)`,`env`] mp_tac) >>
  simp [] >> disch_then (qspec_then `model` mp_tac) >> simp [] >>
  disch_then (qspecl_then [`phi`,
    `CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs`,
    `pre ++ p'.fieldDoms`, `CL_rho0 L`] irule) >>
  (conj_tac >> TRY (rpt gen_tac >> simp [MEM_APPEND] >> strip_tac >> fs [MEM_APPEND] >> NO_TAC)) >>
  rpt gen_tac >> rpt disch_tac >>
  `CL_Model_Fits L (CL_Model_cvalOf L (FST m)) env phi (CL_rho0 L)
    (FOLDR CL_Expr_forallE
     (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs)
     (pre ++ p.fieldDoms)) vs rho'
     (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs)` by
    (first_assum (mp_tac o MATCH_MP CL_fits_rule_transfer) >> disch_then (qspecl_then [`env`,`m`] mp_tac) >>
     (impl_tac >- simp []) >> disch_then (qspecl_then [`cv`,`mI`,`rP`,`isK`,`rules`] mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (qspecl_then [`rl`,`cvj`,`cnP`,`nF`,`TT`] mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (qspecl_then [`pre`,`rest`] mp_tac) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [`p'`,`p`] mp_tac) >>
     (impl_tac >- simp []) >> (impl_tac >- simp []) >> (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [
       `CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs`,
       `phi`,`CL_rho0 L`,`rho'`,`vs`] mp_tac) >> simp []) >>
  qpat_x_assum `!phi rho vs rho'. _ ==> _`
    (qspecl_then [`phi`,`CL_rho0 L`,`vs`,`rho'`] mp_tac) >>
  simp [LENGTH_APPEND] >> strip_tac >>
  `?T0. CL_Denotes L (CL_Model_cvalOf L (FST m)) env phi rho' ty T0` by
    metis_tac [CL_Denotes_of_resolves] >>
  `?L0. CL_Denotes L (CL_Model_cvalOf L (FST m)) env phi rho' lhs L0` by
    metis_tac [CL_Denotes_of_resolves] >>
  `?R0. CL_Denotes L (CL_Model_cvalOf L (FST m)) env phi rho' rhs R0` by
    metis_tac [CL_Denotes_of_resolves] >>
  first_x_assum (qspecl_then [`T0`,`L0`,`R0`] mp_tac) >> simp [] >> strip_tac >>
  first_assum (mp_tac o MATCH_MP CL_eval_of_Denotes) >> disch_then (qspecl_then [`CL_Model_cvalOf L (FST m)`,`env`] mp_tac) >>
  simp [] >> disch_then (qspec_then `model` mp_tac) >> simp [] >>
  disch_then (fn th => map_every (fn (e,v) =>
    mp_tac (Q.SPECL [`phi`,`rho'`,e,v] th)) [(`ty`,`T0`),(`lhs`,`L0`),(`rhs`,`R0`)]) >>
  simp [] >> rpt strip_tac >>
  qpat_x_assum `CL_EqReads _ _` (mp_tac o REWRITE_RULE [CL_EqReads_def]) >>
  disch_then (qspecl_then [`CL_Level_eval phi u`,`T0`,`L0`,`R0`] mp_tac) >>
  simp [CL_Expr_eval_def] >> disch_then SUBST1_TAC >> gvs [] >>
  metis_tac [CL_SetTheory_eqv_mem_univZero, CL_SetTheory_pt_mem_eqv_self]
QED
