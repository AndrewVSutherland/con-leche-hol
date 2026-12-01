Theory CL3_Model_BasisQuot_8
Ancestors
  CLT_Prelude list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Model_Env_Laws CLT_Kernel_Basis_Quot CLT_Kernel_Env CLT_Term_Syntax CLT_Verify_Denote_OpenVars
  CL_Model_Rules_RedSoundKit_4 CLT_SetModel_Value CLT_Kernel_Basis CLT_Kernel_Basis_Builder CLT_Kernel_Expr
  CLT_Kernel_Level CL_Verify_Level_1 CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CL_Semantics_Interp_1 CLT_Term_Const CL_Model_Rules_RedSoundKit_3
  CLT_Semantics_WellDenoted CLT_Kernel_CoreDefs CLT_SetTheory_Derive_Quot CLT_Kernel_Basis_Names
  CL_SetModel_Ops_3 CLT_Kernel_ExprOps CLT_SetTheory_Core CLT_SetModel_Ops CLT_Model_Env_EnvModel
  CLT_Kernel_Inductives_IotaEq CLT_Verify_Level CLT_Verify_EnvPreds CLT_Verify_Denote CL3_SetModel_Value_1
  CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_Semantics_BasisRules_1 CL3_Model_Levels_1
  CL3_Model_Levels_2 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Model_Env_Laws_1
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_SetTheory_Derive_Quot_1 CL3_Model_BasisQuot_1
  CL3_Model_BasisQuot_2 CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6
  CL3_Model_BasisQuot_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality QIF_ind_name:
  CL_ConstantInfo_name CL_quotIndA = CL_quotIndName
Proof
  simp [CL_quotIndA_def, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]
QED

Triviality QIF_names:
  CL_quotIndName <> CL_quotMkName /\ CL_quotIndName <> CL_quotName
Proof
  EVAL_TAC
QED

Triviality QIF_rule:
  CL_Semantics_quotIndRule.ctor = CL_quotMkName /\
  CL_Semantics_quotIndRule.nfields = 1 /\
  CL_Semantics_quotIndRule.fire = CL_RecRuleFire_levels [CL_Level_param CL_uN]
Proof
  simp [CL_Semantics_quotIndRule_def]
QED

Triviality QIF_mk_shape:
  !x. CL_ConstantInfo_atLps CL_quotMkA [x] =
        CL_ConstantInfo_ctorInfo (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x])) 2 1 CL_quotName /\
      (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x])).levelParams = [x]
Proof
  simp [CL_quotMkA_def, CL_ConstantInfo_atLps_def, CL_ConstantInfo_toConstantVal_def,
        CL_ConstantVal_atLps_def]
QED

val QIF_mk_lps = CONJUNCT2 (SPEC_ALL QIF_mk_shape);

Triviality QIF_find:
  !env x. CL_Env_findQ env CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [x]) ==>
  !cvj cnP cnF iT.
  (CL_Env_findQ <|consts := CL_quotIndA :: env.consts; tables := env.tables|>
      CL_Semantics_quotIndRule.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) <=>
   cvj = CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x]) /\
   cnP = 2 /\ cnF = 1 /\ iT = CL_quotName)
Proof
  rpt gen_tac >> strip_tac >>
  simp [QIF_rule, CL_Env_findQ_def, FIND_thm, QIF_ind_name, QIF_names] >>
  qpat_x_assum `CL_Env_findQ _ _ = _` (assume_tac o REWRITE_RULE [CL_Env_findQ_def]) >>
  asm_rewrite_tac [] >> gen_tac >> gen_tac >> gen_tac >> gen_tac >>
  CONV_TAC ((LAND_CONV o LAND_CONV o RAND_CONV) (REWR_CONV (CONJUNCT1 (Q.SPEC `x` QIF_mk_shape)))) >>
  simp [] >> metis_tac []
QED

fun qif_suc 0 = ALL_CONV
  | qif_suc n = numLib.num_CONV THENC RAND_CONV (qif_suc (n-1));

Triviality QIF_motive_level:
  !us pre rr idx body u.
    CL_Expr_stripPis 4 (CL_Expr_instantiateLevelParams
      (CL_ConstantInfo_toConstantVal CL_quotIndA).levelParams us
      (CL_ConstantInfo_toConstantVal CL_quotIndA).type) = SOME (pre,rr) ==>
    CL_Expr_stripPis 1 rr = SOME (idx,body) ==>
    CL_motiveLevelQ pre 0 body = SOME u ==> u = CL_Level_zero
Proof
  SIMP_TAC (srw_ss() ++ numSimps.SUC_FILTER_ss) [CL_quotIndA_def, CL_ConstantInfo_toConstantVal_def,
        CL_quotIndMotive_def, CL_quotIndMk_def, CL_quotRel_def,
        CL_BasisDSL_piI_def, CL_BasisDSL_pi_def, CL_BasisDSL_piA_def,
        CL_BasisDSL_srt_def, CL_BasisDSL_bv_def, CL_BasisDSL_ap2_def,
        CL_BasisDSL_ap3_def, CL_BasisDSL_cnst_def, CL_BasisDSL_prop_def,
        CL_BasisDSL_u_def, CL_Expr_instantiateLevelParams_def, CL_Level_subst_def,
        CL_Expr_stripPis_def] >>
  rpt strip_tac >> gvs [] >>
  FULL_SIMP_TAC (srw_ss() ++ numSimps.SUC_FILTER_ss) [CL_Expr_stripPis_def] >>
  gvs [] >>
  FULL_SIMP_TAC (srw_ss() ++ numSimps.SUC_FILTER_ss)
    [CL_motiveLevelQ_def, CL_Expr_getAppFn_def, CL_Expr_piResult_def,
     CL_List_getD_def, CL_Option_getD_def, oEL_def] >>
  gvs []
QED

fun qif_flat th =
  let fun peel vs ps th =
    if is_forall (concl th) then
      let val (v,_) = dest_forall (concl th) in peel (v::vs) ps (SPEC v th) end
    else if is_imp (concl th) then
      peel vs (fst (dest_imp (concl th))::ps) (UNDISCH th)
    else GENL (rev vs) (foldl (fn (p,t) => DISCH p t) th ps)
  in peel [] [] th end;

(* Lean: ConLeche.Model.quotIndFit  Model_BasisQuot.lean:1014 *)
Theorem CL_Model_quotIndFit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (q:CL_Name) (x:CL_Name) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L <| consts := (CL_quotIndA :: env.consts) ; tables := env.tables |> m2 ==>
          CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
          CL_Env_findQ env CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [x]) ==>
          m2 =
            CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotIndA)
              (\(psi:CL_Name -> num). CL_Term_Term_const CL_Term_BConst_quotInd [psi CL_uN]) ==>
          (!(phi:CL_Name -> num).
             CL_Model_RecRuleFit L <| consts := (CL_quotIndA :: env.consts) ; tables := env.tables |> m2 phi
               (CL_ConstantInfo_toConstantVal CL_quotIndA)
               4
               4
               CL_Semantics_quotIndRule)))
Proof
  rpt strip_tac >>
  drule QIF_find >> strip_tac >>
  qpat_x_assum `!cvj cnP cnF iT. _`
    (fn th => SIMP_TAC (srw_ss()) [th, CL_Model_RecRuleFit_def, CL_Model_RecRuleLevels_def,
      QIF_mk_lps, QIF_rule, CL_recFireLevelCount_def, CL_recFireComparands_def]) >>
  rpt (gen_tac ORELSE disch_tac) >>
  qabbrev_tac `ee = <|consts := CL_quotIndA :: env.consts; tables := env.tables|>` >>
  qabbrev_tac `ks = (CL_ConstantInfo_toConstantVal CL_quotIndA).levelParams` >>
  qabbrev_tac `k = CL_Level_substFn phi ks us CL_uN` >>
  `CL_Model_AcvalParamsAt ee m2` by
    fs [CL_Model_AcvalParamsAt_def, CL_Model_EnvModel_def] >>
  `CL_Level_substFn phi [x] usj x = k` by
    (qpat_x_assum `CL_Level_substFn _ _ _ = CL_Level_substFn _ _ _`
       (fn th => mp_tac (Q.AP_THM th `x`)) >>
     simp [QIF_mk_lps, QIF_rule, CL_recFireComparands_def,
           CL_Model_substFn_one, CL_Level_eval_subst, CL_Level_eval_def, Abbr `k`]) >>
  `TVa = CL_Model_quotIndTy k` by
    (qpat_x_assum `CL_Verify_denote _ _ _ _ _ = SOME TVa` mp_tac >>
     simp [CL_Model_denote_instLevels, Abbr `ee`, Abbr `k`] >>
     qpat_x_assum `m2 = _` (fn th => rewrite_tac [th]) >>
     qspecl_then [`L`,`env`,`m`,`\psi. CL_Term_Term_const CL_Term_BConst_quotInd [psi CL_uN]`,
                 `q`,`x`,`CL_Level_substFn phi ks us`] mp_tac (qif_flat CL_Model_denote_quotIndA_type) >>
     simp []) >>
  `TVja = CL_Model_quotMkTy k` by
    (qpat_x_assum `CL_Verify_denote _ _ _ _ _ = SOME TVja` mp_tac >>
     simp [QIF_mk_lps, CL_Model_denote_instLevels, Abbr `ee`] >>
     qpat_x_assum `m2 = _` (fn th => rewrite_tac [th]) >>
     qspecl_then [`L`,`env`,`m`,`\psi. CL_Term_Term_const CL_Term_BConst_quotInd [psi CL_uN]`,
                 `q`,`x`,`CL_quotIndA`,`CL_Level_substFn phi [x] usj`] mp_tac (qif_flat CL_Model_denote_quotMkTyAt) >>
     simp [QIF_ind_name, QIF_names]) >>
  qpat_x_assum `CL_Model_RuleParamsRead _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp [CL_Model_RuleParamsRead_def, QIF_rule] >> strip_tac >>
  `?x1 x2 x3 x4. xs = [x1;x2;x3;x4]` by
    (qpat_x_assum `LENGTH xs = 4` mp_tac >>
     CONV_TAC (LAND_CONV (RAND_CONV (qif_suc 4))) >>
     PURE_REWRITE_TAC [LENGTH_EQ_NUM] >> strip_tac >> gvs [] >> metis_tac []) >>
  `?p1 p2. ps = [p1;p2]` by
    (qpat_x_assum `LENGTH ps = 2` mp_tac >>
     CONV_TAC (LAND_CONV (RAND_CONV (qif_suc 2))) >>
     PURE_REWRITE_TAC [LENGTH_EQ_NUM] >> strip_tac >> gvs [] >> metis_tac []) >>
  qpat_x_assum `xs = _` SUBST_ALL_TAC >> qpat_x_assum `ps = _` SUBST_ALL_TAC >>
  qpat_x_assum `TVa = _` SUBST_ALL_TAC >> qpat_x_assum `TVja = _` SUBST_ALL_TAC >>
  qabbrev_tac `vv = CL_Semantics_interp L rho` >>
  `vv p1 = vv x1 /\ vv p2 = vv x2` by
    (qpat_x_assum `!i. i < 2 ==> _`
       (fn th => mp_tac (Q.SPEC `0` th) >> mp_tac (Q.SPEC `1` th)) >>
     simp [Abbr `vv`, CL_List_getD_def, CL_Option_getD_def] >>
     SIMP_TAC (srw_ss() ++ numSimps.SUC_FILTER_ss) [oEL_def]) >>
  `CL_Model_TeleFit L rho (CL_Model_quotIndTy k) [vv x1;vv x2;vv x3;vv x4] (vv mid)` by
    (qspecl_then [`L`,`rho`,`CL_Model_quotIndTy k`,`[x1;x2;x3;x4]`,`mid`]
       mp_tac CL_Model_Rules_teleFit_of_teleFitPA >>
     simp [Abbr `vv`, SF numSimps.SUC_FILTER_ss, CL_Model_quotIndTy_def,
           CL_Model_Rules_PiChain_def]) >>
  qpat_x_assum `CL_Model_TeleFit L rho _ _ _`
    (assume_tac o REWRITE_RULE [CL_Model_quotIndTy_def]) >>
  ntac 4 (qpat_x_assum `CL_Model_TeleFit _ _ (CL_Term_Term_pi _ _) (_::_) _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [Once CL_Model_TeleFit_cases])) >>
  `L.Mem (vv x1) (CL_SetTheory_univ L k)` by
    fs [CL_Semantics_interp_def] >>
  `L.Mem (vv x2) (CL_SetModel_relSpace L (vv x1))` by
    gvs [CL_Model_quotRelTy_interp] >>
  `L.Mem (vv x3) (CL_Model_quotIndMotiveSpace L k (vv x1) (vv x2))` by
    gvs [CL_Model_quotIndMotiveTy_interp] >>
  conj_tac
  >- (rpt strip_tac >> irule CL_Model_Rules_teleFitPA_of_teleFit >>
      simp [SF numSimps.SUC_FILTER_ss, CL_Model_quotMkTy_def, CL_Model_Rules_PiChain_def] >>
      qexists_tac `CL_Semantics_interp L
        (CL_Semantics_cons (vv x2) (CL_Semantics_cons (vv x1) rho))
        (CL_Term_Term_pi (CL_Term_Term_bvar 1)
           (CL_Term_Term_app (CL_Term_Term_app
              (CL_Term_Term_const CL_Term_BConst_quot [k]) (CL_Term_Term_bvar 2)) (CL_Term_Term_bvar 1)))` >>
      fs [Abbr `vv`] >>
      rpt (irule CL_Model_TeleFit_cons >> simp [CL_Semantics_interp_sort, CL_Model_quotRelTy_interp]) >>
      irule CL_Model_TeleFit_nil) >>
  SIMP_TAC (srw_ss()) [QIF_rule] >> rpt gen_tac >> strip_tac >> rpt strip_tac >>
  `?a. fs = [a]` by
    (qpat_x_assum `LENGTH fs = 1` mp_tac >>
     CONV_TAC (LAND_CONV (RAND_CONV (qif_suc 1))) >> simp [LENGTH_EQ_NUM]) >>
  qpat_x_assum `fs = [_]` SUBST_ALL_TAC >>
  `CL_Model_TeleFit L rho (CL_Model_quotMkTy k) [vv p1;vv p2;vv a] (vv restC)` by
    (qspecl_then [`L`,`rho`,`CL_Model_quotMkTy k`,`[p1;p2;a]`,`restC`]
       mp_tac CL_Model_Rules_teleFit_of_teleFitPA >>
     fs [Abbr `vv`, SF numSimps.SUC_FILTER_ss, CL_Model_quotMkTy_def,
         CL_Model_Rules_PiChain_def]) >>
  qpat_x_assum `CL_Model_TeleFit L rho (CL_Model_quotMkTy _) _ _`
    (assume_tac o REWRITE_RULE [CL_Model_quotMkTy_def]) >>
  ntac 3 (qpat_x_assum `CL_Model_TeleFit _ _ (CL_Term_Term_pi _ _) (_::_) _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [Once CL_Model_TeleFit_cases])) >>
  `L.Mem (vv a) (vv x1)` by
    gvs [SF numSimps.SUC_FILTER_ss, CL_Semantics_interp_def, CL_Semantics_cons_def] >>
  qabbrev_tac `qc = CL_SetTheory_quotClass L k (vv x1) (vv x2) (vv a)` >>
  `L.Mem qc (CL_SetTheory_quotSet L k (vv x1) (vv x2))` by
    (simp [Abbr `qc`] >> irule CL_SetTheory_quotClass_mem >> simp []) >>
  qabbrev_tac `major = CL_Term_Term_mkAppN
       (m2 CL_quotMkName (CL_Level_substFn phi [x]
          [CL_Level_subst ks us (CL_Level_param CL_uN)])) [p1;p2;a]` >>
  `vv major = qc` by
    (simp [Abbr `major`, Abbr `qc`, Abbr `vv`] >>
     qpat_x_assum `m2 = _` (fn th => rewrite_tac [th]) >>
     simp [CL_Verify_acvalWith_ne, QIF_ind_name, ONCE_REWRITE_RULE [EQ_SYM_EQ] (CONJUNCT1 QIF_names)] >>
     qspecl_then [`L`,`env`,`m`,`x`,`CL_Level_substFn phi [x] [CL_Level_subst ks us (CL_Level_param CL_uN)]`]
       mp_tac (qif_flat CL_Model_quotMkLeafVal) >>
     simp [] >> disch_then (fn th => rewrite_tac [th]) >>
     simp [CL_Term_Term_mkAppN_def, CL_Semantics_interp_def, CL_SetModel_bval_def,
           CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def,
           CL_Model_substFn_one, CL_Level_eval_subst, CL_Level_eval_def, Abbr `k`] >>
     irule CL_SetModel_quotMkV_app >> gvs [markerTheory.Abbrev_def]) >>
  `L.Mem qc (CL_Semantics_interp L
      (CL_Semantics_cons (vv x4) (CL_Semantics_cons (vv x3)
        (CL_Semantics_cons (vv x2) (CL_Semantics_cons (vv x1) rho))))
      (CL_Model_quotApp k 3 2))` by
    (qspecl_then [`L`,`k`,`3`,`2`,
        `CL_Semantics_cons (vv x4) (CL_Semantics_cons (vv x3)
          (CL_Semantics_cons (vv x2) (CL_Semantics_cons (vv x1) rho)))`,
        `vv x1`,`vv x2`] mp_tac (qif_flat CL_Model_quotApp_data) >>
     simp [SF numSimps.SUC_FILTER_ss, CL_Semantics_cons_def]) >>
  `CL_Model_TeleFit L rho (CL_Model_quotIndTy k)
     [vv x1;vv x2;vv x3;vv x4;vv major] (CL_SetTheory_app L (vv x3) qc)` by
    (simp [CL_Model_quotIndTy_def] >>
     ntac 5 (irule CL_Model_TeleFit_cons >> simp [CL_Semantics_interp_sort, CL_Model_quotRelTy_interp]) >>
     simp [SF numSimps.SUC_FILTER_ss, Once CL_Model_TeleFit_cases, CL_Semantics_interp_app, CL_Semantics_interp_bvar,
           CL_Semantics_cons_def]) >>
  `?restR. CL_Model_TeleFitPA L rho (CL_Model_quotIndTy k) [x1;x2;x3;x4;major] restR` by
    (qspecl_then [`L`,`rho`,`[x1;x2;x3;x4;major]`,`CL_Model_quotIndTy k`,
        `CL_SetTheory_app L (vv x3) qc`] mp_tac CL_Model_Rules_teleFitPA_of_teleFit >>
     fs [Abbr `vv`, SF numSimps.SUC_FILTER_ss, CL_Model_quotIndTy_def,
         CL_Model_Rules_PiChain_def] >> gvs [markerTheory.Abbrev_def]) >>
  qexists_tac `restR` >> conj_tac
  >- gvs [markerTheory.Abbrev_def] >>
  `CL_Model_TeleFit L rho (CL_Model_quotIndTy k)
     [vv x1;vv x2;vv x3;vv x4;vv major] (vv restR)` by
    (qspecl_then [`L`,`rho`,`CL_Model_quotIndTy k`,`[x1;x2;x3;x4;major]`,`restR`]
       mp_tac CL_Model_Rules_teleFit_of_teleFitPA >>
     fs [Abbr `vv`, SF numSimps.SUC_FILTER_ss, CL_Model_quotIndTy_def,
         CL_Model_Rules_PiChain_def] >> gvs [markerTheory.Abbrev_def]) >>
  `vv restR = CL_SetTheory_app L (vv x3) qc` by
    (qspecl_then [`L`,`rho`,`CL_Model_quotIndTy k`,`[vv x1;vv x2;vv x3;vv x4;vv major]`,
        `vv restR`,`CL_SetTheory_app L (vv x3) qc`]
       mp_tac (qif_flat CL_Model_TeleFit_rest_unique) >> simp []) >>
  rpt gen_tac >> rpt disch_tac >>
  `u = CL_Level_zero` by (gvs [Abbr `ks`] >> metis_tac [QIF_motive_level]) >>
  qspecl_then [`L`,`CL_SetTheory_quotSet L k (vv x1) (vv x2)`,`vv x3`,`qc`,
      `\a. CL_SetTheory_univ L 0`] mp_tac CL_SetModel_app_mem_piV >>
  gvs [CL_Level_eval_def, CL_Model_quotIndMotiveSpace_def]
QED
