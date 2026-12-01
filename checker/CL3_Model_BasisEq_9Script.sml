Theory CL3_Model_BasisEq_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Model_Env_Laws CL_Semantics_Interp_1 CLT_Kernel_Env CLT_Term_Syntax CLT_Verify_Denote_OpenVars
  CL_Model_Rules_RedSoundKit_4 CLT_Kernel_Basis_Names CLT_Kernel_Basis_Builder CLT_Kernel_Expr
  CLT_SetTheory_Derive_Pt CLT_Kernel_Level CLT_Kernel_Basis_Eq CL_Verify_Level_1 CLT_Kernel_Name
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CL_Model_Rules_RedSoundKit_3
  CLT_Semantics_WellDenoted CLT_Kernel_CoreDefs CL_SetModel_Ops_3 CLT_Kernel_ExprOps CLT_Term_Subst
  CL_SetTheory_Derive_Graphs_1 CLT_SetTheory_Core CLT_SetModel_Ops CLT_Verify_EnvPreds CLT_Model_Env_EnvModel
  CL_Semantics_Kit_1 CLT_Kernel_Inductives_IotaEq CLT_Verify_Level CLT_Model_Currency CLT_Verify_Denote
  CL3_Semantics_EqTower_1 CL3_Model_Levels_1 CL3_Model_Levels_2 CL3_Model_EqTower_1 CL3_SetTheory_Derive_Pt_1
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Semantics_BasisRules_1 CL3_Model_Env_Laws_1
  CL3_Verify_EnvPreds_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_BasisEq_1
  CL3_Model_BasisEq_2 CL3_Model_BasisEq_3 CL3_Model_BasisEq_4 CL3_Model_BasisEq_5 CL3_Model_BasisEq_6
  CL3_Model_BasisEq_7 CL3_Model_BasisEq_8
  CL_EvalLemmas CL_Verify_Denote_Inst_1 CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun eqRec_set_rule th = MATCH_MP th (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``);

fun eqRec_env_rule th =
  MATCH_MP (Q.SPECL [`env`,`m`] (eqRec_set_rule th))
    (ASSUME ``CL_Model_EnvModel (L:'V CL_SetTheory_ops) env m``);

Theorem eqRec_name_distinct[local]:
  CL_ConstantInfo_name CL_eqRecA <> CL_eqName /\
  CL_ConstantInfo_name CL_eqRecA <> CL_eqReflName /\
  CL_eqReflName <> CL_ConstantInfo_name CL_eqRecA
Proof
  simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def,
        CL_eqRecA_def, CL_eqName_def, CL_eqReflName_def, CL_Str_11]
QED

Theorem eqRec_motive_level[local]:
  CL_Expr_stripPis 4
    (CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal CL_eqRecA).levelParams us
      (CL_ConstantInfo_toConstantVal CL_eqRecA).type) = SOME (pre,rest) ==>
  CL_Expr_stripPis 2 rest = SOME (idx,body) ==>
  CL_motiveLevelQ pre 1 body = SOME u ==>
  CL_Level_eval phi u =
    CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_eqRecA).levelParams us CL_u1N
Proof
  simp [CL_eqRecA_def, CL_ConstantInfo_toConstantVal_def, CL_eqRecMotive_def,
        CL_BasisDSL_piI_def, CL_BasisDSL_pi_def, CL_BasisDSL_srt_def, CL_BasisDSL_bv_def,
        CL_BasisDSL_ap2_def, CL_BasisDSL_ap3_def, CL_BasisDSL_cnst_def,
        CL_BasisDSL_u_def, CL_BasisDSL_u1_def, CL_Expr_instantiateLevelParams_def,
        numLib.SUC_RULE CL_Expr_stripPis_def, CL_motiveLevelQ_def, CL_Expr_getAppFn_def, CL_Expr_piResult_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_def, CL_Level_eval_subst,
        CL_Level_eval_def, CL_BasisDSL_u1N_def, CL_BasisDSL_bn_def, CL_u1N_def] >>
  rpt strip_tac >> gvs [numLib.SUC_RULE CL_Expr_stripPis_def, CL_motiveLevelQ_def, CL_Expr_getAppFn_def,
    CL_Expr_piResult_def, CL_List_getD_def, CL_Option_getD_def, oEL_def, CL_Level_eval_subst, CL_Level_eval_def]
QED

Theorem eqRec_list4[local]:
  LENGTH xs = 4 ==> ?a b c d. xs = [a;b;c;d]
Proof
  Cases_on `xs` >> simp [] >> Cases_on `t` >> simp [] >> Cases_on `t'` >> simp [] >>
  Cases_on `t` >> simp [] >> Cases_on `t'` >> simp [] >> decide_tac
QED

Theorem eqRec_list3[local]:
  LENGTH xs = 3 ==> ?a b c. xs = [a;b;c]
Proof
  Cases_on `xs` >> simp [] >> Cases_on `t` >> simp [] >> Cases_on `t'` >> simp [] >> Cases_on `t` >> simp [] >> decide_tac
QED

Theorem eqRec_list2[local]:
  LENGTH xs = 2 ==> ?a b. xs = [a;b]
Proof
  Cases_on `xs` >> simp [] >> Cases_on `t` >> simp [] >> Cases_on `t'` >> simp [] >> decide_tac
QED

Theorem eqRec_pin[local]:
  CL_Model_TeleFitPA L rho (CL_Model_eqReflTy psi) [p1;p2] rest ==>
  CL_Model_IotaIndexPin L rho rest 2 5 4 [x1;x2;x3;x4;b] ==>
  CL_Semantics_interp L rho b = CL_Semantics_interp L rho p2
Proof
  simp [CL_Model_eqReflTy_def, Once CL_Model_TeleFitPA_cases,
        CL_Term_Term_inst_def, CL_Term_Term_liftN_zero] >> strip_tac >>
  gvs [Once CL_Model_TeleFitPA_cases] >> gvs [Once CL_Model_TeleFitPA_cases] >>
  simp [CL_Model_IotaIndexPin_def] >> strip_tac >> drule eqRec_list3 >> strip_tac >>
  gvs [CL_Model_eqSpine_def, CL_Term_Term_inst_def, CL_Term_Term_mkAppN_def,
       CL_Term_Term_liftN_zero, CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

Theorem eqRec_rule_fields[local]:
  CL_Semantics_eqRecRule.ctor = CL_eqReflName /\
  CL_Semantics_eqRecRule.nfields = 0 /\
  CL_Semantics_eqRecRule.fire = CL_RecRuleFire_plain
Proof
  simp [CL_Semantics_eqRecRule_def]
QED

Theorem eqRec_refl_levels[local]:
  (CL_ConstantInfo_toConstantVal CL_eqReflA).levelParams = [CL_uN]
Proof
  simp [CL_eqReflA_def, CL_ConstantInfo_toConstantVal_def, CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def]
QED

Theorem eqRec_refl_ctor[local]:
  CL_eqReflA = CL_ConstantInfo_ctorInfo (CL_ConstantInfo_toConstantVal CL_eqReflA) 2 0 CL_eqName
Proof
  simp [CL_eqReflA_def, CL_ConstantInfo_toConstantVal_def]
QED

Theorem eqRec_prefix[local]:
  CL_Model_TeleFit L rho (CL_Model_eqRecTy psi) [v1;v2;v3;v4] r ==>
  L.Mem v1 (CL_SetTheory_univ L (psi CL_uN)) /\ L.Mem v2 v1 /\
  L.Mem v3 (CL_Semantics_interp L (CL_Semantics_cons v2 (CL_Semantics_cons v1 rho))
    (CL_Model_eqRecMotiveTy psi)) /\
  L.Mem v4 (CL_Semantics_interp L (CL_Semantics_cons v3 (CL_Semantics_cons v2 (CL_Semantics_cons v1 rho)))
    (CL_Model_eqRecMinorTy psi))
Proof
  simp [CL_Model_eqRecTy_def, Once CL_Model_TeleFit_cases] >>
  simp [Once CL_Model_TeleFit_cases] >> simp [Once CL_Model_TeleFit_cases] >>
  simp [Once CL_Model_TeleFit_cases, CL_Semantics_interp_def, numLib.SUC_RULE CL_Semantics_cons_def]
QED

Theorem eqRec_full[local]:
  L.Mem v1 (CL_SetTheory_univ L (psi CL_uN)) ==>
  L.Mem v2 v1 ==>
  L.Mem v3 (CL_Semantics_interp L (CL_Semantics_cons v2 (CL_Semantics_cons v1 rho))
    (CL_Model_eqRecMotiveTy psi)) ==>
  L.Mem v4 (CL_Semantics_interp L (CL_Semantics_cons v3 (CL_Semantics_cons v2 (CL_Semantics_cons v1 rho)))
    (CL_Model_eqRecMinorTy psi)) ==>
  L.Mem b v1 ==>
  L.Mem p (CL_Semantics_interp L
    (CL_Semantics_cons b (CL_Semantics_cons v4 (CL_Semantics_cons v3 (CL_Semantics_cons v2 (CL_Semantics_cons v1 rho)))))
    (CL_Model_eqSpine psi 4 3 0)) ==>
  CL_Model_TeleFit L rho (CL_Model_eqRecTy psi) [v1;v2;v3;v4;b;p]
    (CL_SetTheory_app L (CL_SetTheory_app L v3 b) p)
Proof
  simp [CL_Model_eqRecTy_def] >> rpt disch_tac >>
  rpt (irule CL_Model_TeleFit_cons >>
       simp [CL_Semantics_interp_def, numLib.SUC_RULE CL_Semantics_cons_def]) >>
  simp [Once CL_Model_TeleFit_cases, CL_Semantics_interp_def, numLib.SUC_RULE CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.eqRecFit  Model_BasisEq.lean:925 *)
Theorem CL_Model_eqRecFit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L <| consts := (CL_eqRecA :: env.consts) ; tables := env.tables |> m2 ==>
          CL_Env_findQ env CL_eqName = SOME CL_eqI ==>
          CL_Env_findQ env CL_eqReflName = SOME CL_eqReflA ==>
          (!(psi:CL_Name -> num). m CL_eqName psi = CL_Semantics_eqValT psi) ==>
          (!(psi:CL_Name -> num). m CL_eqReflName psi = CL_Semantics_eqReflValT psi) ==>
          m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name CL_eqRecA) CL_Semantics_eqRecValT ==>
          (!(phi:CL_Name -> num).
             CL_Model_RecRuleFit L <| consts := (CL_eqRecA :: env.consts) ; tables := env.tables |> m2 phi
               (CL_ConstantInfo_toConstantVal CL_eqRecA)
               5
               4
               CL_Semantics_eqRecRule)))
Proof
  rpt gen_tac >> disch_tac >> rpt (gen_tac ORELSE disch_tac) >>
  qabbrev_tac `ee = <| consts := CL_eqRecA :: env.consts; tables := env.tables |>` >>
  PURE_REWRITE_TAC [CL_Model_RecRuleFit_def] >> conj_tac
  >- simp [CL_Model_RecRuleLevels_def, eqRec_rule_fields, CL_recFireLevelCount_def] >>
  PURE_REWRITE_TAC [eqRec_rule_fields, CL_recFireComparands_def, CL_RecRuleFire_case_def, FST,
                    EVAL ``5 - 4:num``, EVAL ``1 + 1:num``] >>
  `CL_Env_findQ ee CL_eqReflName = SOME CL_eqReflA` by (
    Cases_on `env` >> fs [Abbr`ee`, CL_Env_findQ_cons, eqRec_name_distinct, CL_Env_findQ_def]) >>
  `CL_Model_AcvalParamsAt ee m2` by
    fs [Abbr`ee`, CL_Model_AcvalParamsAt_def, CL_Model_EnvModel_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_ConstantInfo_ctorInfo cvj cnP cnF iT = CL_eqReflA` by
    metis_tac [optionTheory.SOME_11] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [CL_ConstantInfo_11] o C TRANS eqRec_refl_ctor) >>
  rpt (qpat_x_assum `cvj = CL_ConstantInfo_toConstantVal CL_eqReflA` SUBST_ALL_TAC ORELSE
       qpat_x_assum `cnP = 2` SUBST_ALL_TAC ORELSE
       qpat_x_assum `cnF = 0` SUBST_ALL_TAC) >>
  qabbrev_tac `psi = CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_eqRecA).levelParams us` >>
  qabbrev_tac `theta = CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_eqReflA).levelParams usj` >>
  `theta CL_uN = psi CL_uN` by (
    qpat_x_assum `theta = CL_Level_substFn _ _ (MAP _ _)`
      (mp_tac o C AP_THM ``CL_uN``) >>
    simp [Abbr`theta`, Abbr`psi`, eqRec_refl_levels, CL_Level_substFn_def,
          CL_Level_eval_subst, CL_Level_eval_def]) >>
  `TVa = CL_Model_eqRecTy psi` by (
    qpat_x_assum `CL_Verify_denote m2 ee phi 0 (CL_Expr_instantiateLevelParams _ us _) = SOME TVa`
      mp_tac >>
    simp_tac bool_ss [CL_Model_denote_instLevels, ASSUME ``CL_Model_AcvalParamsAt ee m2``] >>
    qspecl_then [`CL_Semantics_eqRecValT`,`psi`] mp_tac (eqRec_env_rule CL_Model_denote_eqRecA_type) >>
    simp [Abbr`ee`, Abbr`psi`]) >>
  `TVja = CL_Model_eqReflTy theta` by (
    qpat_x_assum `CL_Verify_denote m2 ee phi 0 (CL_Expr_instantiateLevelParams _ usj _) = SOME TVja`
      mp_tac >>
    simp_tac bool_ss [CL_Model_denote_instLevels, ASSUME ``CL_Model_AcvalParamsAt ee m2``] >>
    qspecl_then [`CL_Semantics_eqRecValT`,`CL_eqRecA`,`theta`]
      mp_tac (eqRec_env_rule CL_Model_denote_eqReflTy) >>
    simp [Abbr`ee`, Abbr`theta`, eqRec_name_distinct]) >>
  qpat_x_assum `TVa = CL_Model_eqRecTy psi` SUBST_ALL_TAC >> qpat_x_assum `TVja = CL_Model_eqReflTy theta` SUBST_ALL_TAC >>
  drule eqRec_list4 >> strip_tac >>
  qpat_x_assum `xs = [a;b;c;d]` SUBST_ALL_TAC >>
  qpat_x_assum `CL_Model_RuleParamsRead _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [CL_Model_RuleParamsRead_def, eqRec_rule_fields]) >>
  drule eqRec_list2 >> strip_tac >>
  qpat_x_assum `ps = [_;_]` SUBST_ALL_TAC >>
  rename1 `CL_Model_TeleFitPA L rho (CL_Model_eqRecTy psi) [x1;x2;x3;x4] mid` >>
  rename1 `CL_Model_TeleFitPA L rho (CL_Model_eqReflTy theta) ([p1;p2] ++ _) _` >>
  `CL_Semantics_interp L rho p1 = CL_Semantics_interp L rho x1 /\
   CL_Semantics_interp L rho p2 = CL_Semantics_interp L rho x2` by (
    qpat_x_assum `!i. i < 2 ==> _` (fn th =>
      mp_tac (SPEC ``0:num`` th) >> mp_tac (SPEC ``1:num`` th)) >>
    simp [CL_List_getD_def, CL_Option_getD_def, oEL_def]) >>
  qabbrev_tac `v1 = CL_Semantics_interp L rho x1` >>
  qabbrev_tac `v2 = CL_Semantics_interp L rho x2` >>
  qabbrev_tac `v3 = CL_Semantics_interp L rho x3` >>
  qabbrev_tac `v4 = CL_Semantics_interp L rho x4` >>
  `CL_Model_TeleFit L rho (CL_Model_eqRecTy psi) [v1;v2;v3;v4]
      (CL_Semantics_interp L rho mid)` by (
    simp [Abbr`v1`,Abbr`v2`,Abbr`v3`,Abbr`v4`] >>
    qspecl_then [`L`,`rho`,`CL_Model_eqRecTy psi`,`[x1;x2;x3;x4]`,`mid`] mp_tac
       CL_Model_Rules_teleFit_of_teleFitPA >>
    simp [numLib.SUC_RULE CL_Model_Rules_PiChain_def,CL_Model_eqRecTy_def] >>
    metis_tac [CL_Model_eqRecTy_def]) >>
  drule eqRec_prefix >> strip_tac >>
  `L.Mem v3 (CL_Model_eqRecMotiveSpace L (psi CL_u1N) v1 v2)` by (
    qspecl_then [`psi`,`v1`,`v2`,`rho`] mp_tac (eqRec_set_rule CL_Model_eqRecMotiveTy_data) >>
    simp [] >> strip_tac >> fs []) >>
  conj_tac
  >- (
    rpt strip_tac >> irule CL_Model_Rules_teleFitPA_of_teleFit >> simp [CL_Model_eqReflTy_def,
        numLib.SUC_RULE CL_Model_Rules_PiChain_def] >>
    qexists_tac `CL_Semantics_interp L (CL_Semantics_cons v2 (CL_Semantics_cons v1 rho))
         (CL_Model_eqSpine theta 1 0 0)` >>
    simp [CL_List_getD_def, CL_Option_getD_def, oEL_def] >>
    rpt (irule CL_Model_TeleFit_cons >> simp [CL_Semantics_interp_def, CL_Semantics_cons_def]) >>
    irule CL_Model_TeleFit_nil) >>
  rpt strip_tac >>
  qpat_x_assum `LENGTH fs = 0` (SUBST_ALL_TAC o REWRITE_RULE [LENGTH_NIL]) >>
  qpat_x_assum `LENGTH is = 1` (strip_assume_tac o REWRITE_RULE [LENGTH_EQ_1]) >>
  qpat_x_assum `is = [_]` SUBST_ALL_TAC >>
  rename1 `CL_Model_IotaIndexPin L rho restC 2 5 4 ([x1;x2;x3;x4] ++ [b])` >>
  `CL_Semantics_interp L rho b = v2` by (
    qspecl_then [`L`,`theta`,`rho`,`p1`,`p2`,`restC`,`x1`,`x2`,`x3`,`x4`,`b`] mp_tac
      (Q.GENL [`L`,`psi`,`rho`,`p1`,`p2`,`rest`,`x1`,`x2`,`x3`,`x4`,`b`] eqRec_pin) >>
    fs []) >>
  PURE_REWRITE_TAC [APPEND] >>
  qabbrev_tac `major = CL_Term_Term_mkAppN (m2 CL_eqReflName theta) [p1;p2]` >>
  `CL_Semantics_interp L rho major = CL_SetTheory_pt L` by
    simp [Abbr`major`, CL_Verify_acvalWith_ne, eqRec_name_distinct, CL_Term_Term_mkAppN_def,
          CL_Semantics_interp_def, CL_Model_eqReflValT_interp, CL_SetTheory_app_pt] >>
  `L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L
    (CL_Semantics_cons v2 (CL_Semantics_cons v4 (CL_Semantics_cons v3 (CL_Semantics_cons v2 (CL_Semantics_cons v1 rho)))))
    (CL_Model_eqSpine psi 4 3 0))` by (
    qspecl_then [`psi`,`4`,`3`,`0`,
        `CL_Semantics_cons v2 (CL_Semantics_cons v4 (CL_Semantics_cons v3 (CL_Semantics_cons v2 (CL_Semantics_cons v1 rho))))`,
        `v1`,`v2`,`v2`] mp_tac (eqRec_set_rule CL_Model_eqSpine_interp) >>
    simp [numLib.SUC_RULE CL_Semantics_cons_def] >> metis_tac [CL_SetTheory_pt_mem_eqv_self]) >>
  `CL_Model_TeleFit L rho (CL_Model_eqRecTy psi)
      (MAP (CL_Semantics_interp L rho) [x1;x2;x3;x4;b;major])
      (CL_SetTheory_app L (CL_SetTheory_app L v3 v2) (CL_SetTheory_pt L))` by (
    simp [] >> irule eqRec_full >> simp []) >>
  `CL_Model_Rules_PiChain (LENGTH [x1;x2;x3;x4;b;major]) (CL_Model_eqRecTy psi)` by
    simp [numLib.SUC_RULE CL_Model_Rules_PiChain_def,CL_Model_eqRecTy_def] >>
  `?restR. CL_Model_TeleFitPA L rho (CL_Model_eqRecTy psi) [x1;x2;x3;x4;b;major] restR` by
    metis_tac [CL_Model_Rules_teleFitPA_of_teleFit] >>
  pop_assum strip_assume_tac >>
  qexists_tac `restR` >> simp [] >>
  `CL_Semantics_interp L rho restR =
      CL_SetTheory_app L (CL_SetTheory_app L v3 v2) (CL_SetTheory_pt L)` by
    metis_tac [CL_Model_TeleFit_rest_unique, CL_Model_Rules_teleFit_of_teleFitPA] >>
  rpt strip_tac >>
  `CL_Level_eval phi u = psi CL_u1N` by (
    simp [Abbr`psi`] >> metis_tac [eqRec_motive_level]) >>
  asm_rewrite_tac [] >>
  `L.Mem (CL_SetTheory_app L v3 v2)
     (CL_SetModel_piV L (CL_SetTheory_eqv L v2 v2) (\x. CL_SetTheory_univ L (psi CL_u1N)))` by (
    qspecl_then [`L`,`v1`,`v3`,`v2`,
      `\b. CL_SetModel_piV L (CL_SetTheory_eqv L v2 b) (\x. CL_SetTheory_univ L (psi CL_u1N))`]
      mp_tac CL_SetModel_app_mem_piV >>
    fs [CL_Model_eqRecMotiveSpace_def]) >>
  qspecl_then [`L`,`CL_SetTheory_eqv L v2 v2`,`CL_SetTheory_app L v3 v2`,`CL_SetTheory_pt L`,
     `\x. CL_SetTheory_univ L (psi CL_u1N)`] mp_tac CL_SetModel_app_mem_piV >>
  simp [eqRec_set_rule CL_SetTheory_pt_mem_eqv_self]
QED
