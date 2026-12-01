Theory CL3_Model_BasisQuot_24
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Basis_Quot CLT_Kernel_Env CLT_Term_Syntax CLT_Verify_Denote_OpenVars CLT_SetModel_Value
  CLT_Kernel_Basis CLT_Kernel_Basis_Builder CLT_Kernel_Expr CLT_SetTheory_Derive_Pt CLT_Kernel_Level
  CL_Semantics_Kit_1 CL_Verify_Level_1 CLT_Kernel_Name CL_SetModel_Ops_3 CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Univ_1 CL_Semantics_Interp_1
  CLT_Model_Env_Laws CLT_Term_Const CLT_Semantics_WellDenoted CLT_Kernel_CoreDefs CLT_SetTheory_Derive_Quot
  CLT_Kernel_Basis_Names CLT_Verify_EnvPreds CLT_Term_Subst CLT_SetTheory_Core CLT_SetModel_Ops
  CLT_Model_Env_EnvModel CL_SetModel_Ops_2 CLT_Verify_Level CLT_Verify_Denote CL3_SetModel_Value_1
  CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_Semantics_BasisRules_1
  CL3_Verify_Denote_Pinned_1 CL3_SetTheory_Derive_Quot_1 CL3_Model_Levels_1 CL3_Model_Levels_2
  CL3_Model_Env_Laws_1 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2 CL3_Model_BasisQuot_3
  CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6 CL3_Model_BasisQuot_7 CL3_Model_BasisQuot_8
  CL3_Model_BasisQuot_9 CL3_Model_BasisQuot_10 CL3_Model_BasisQuot_11 CL3_Model_BasisQuot_12
  CL3_Model_BasisQuot_13 CL3_Model_BasisQuot_14 CL3_Model_BasisQuot_15 CL3_Model_BasisQuot_16
  CL3_Model_BasisQuot_17 CL3_Model_BasisQuot_18 CL3_Model_BasisQuot_19 CL3_Model_BasisQuot_20
  CL3_Model_BasisQuot_21 CL3_Model_BasisQuot_22 CL3_Model_BasisQuot_23
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem quotLift_name_distinct[local]:
  CL_quotMkName <> CL_ConstantInfo_name CL_quotLiftA /\
  CL_ConstantInfo_name CL_quotLiftA <> CL_quotMkName /\
  CL_ConstantInfo_name CL_quotLiftA <> CL_quotName
Proof
  EVAL_TAC
QED

Theorem quotLift_mk_lookup_parts[local]:
  !x. CL_ConstantInfo_atLps CL_quotMkA [x] =
      CL_ConstantInfo_ctorInfo
        (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x])) 2 1 CL_quotName /\
      (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x])).levelParams = [x]
Proof
  simp [CL_ConstantInfo_atLps_def, CL_ConstantVal_atLps_def,
        CL_quotMkA_def, CL_ConstantInfo_toConstantVal_def]
QED

Theorem quotLift_rule_fields[local]:
  CL_Semantics_quotLiftRule.ctor = CL_quotMkName /\
  CL_Semantics_quotLiftRule.nfields = 1 /\
  CL_Semantics_quotLiftRule.fire = CL_RecRuleFire_levels [CL_Level_param CL_uN]
Proof
  simp [CL_Semantics_quotLiftRule_def]
QED

Theorem quotLift_fit_cons[local]:
  CL_Model_TeleFitPA L rho (CL_Term_Term_pi A B) (a::xs) r <=>
  L.Mem (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho A) /\
  CL_Model_TeleFitPA L rho (CL_Term_Term_inst B a 0) xs r
Proof
  simp [Once CL_Model_TeleFitPA_cases]
QED

Theorem quotLift_cons_num[local]:
  CL_Semantics_cons z rho 1 = rho 0 /\
  CL_Semantics_cons z rho 2 = rho 1 /\
  CL_Semantics_cons z rho 3 = rho 2 /\
  CL_Semantics_cons z rho 4 = rho 3
Proof
  EVAL_TAC
QED

Theorem quotLift_lv_num[local]:
  CL_Term_lv [u] 0 = u /\ CL_Term_lv [u;v] 0 = u /\ CL_Term_lv [u;v] 1 = v
Proof
  EVAL_TAC
QED

Theorem quotLift_spine_lengths[local]:
  (LENGTH (xs:CL_Term_Term list) = 5 <=> ?a b c d e. xs = [a;b;c;d;e]) /\
  (LENGTH (ys:CL_Term_Term list) = 3 <=> ?a b c. ys = [a;b;c])
Proof
  let
    val snocases = List.nth (CONJUNCTS LENGTH_EQ_NUM,1)
    fun step n = CONV_RULE (LAND_CONV (RAND_CONV EVAL))
      (Q.SPEC n (Q.SPEC `ls` snocases))
  in simp (CONJUNCT1 LENGTH_EQ_NUM :: map step [`4`,`3`,`2`,`1`,`0`]) >> metis_tac [] end
QED

fun quotLift_setlaw th tac =
  qpat_assum `CL_SetTheory L` (tac o MATCH_MP th);

fun quotLift_read th tac =
  quotLift_setlaw th (fn st =>
    qpat_assum `CL_Model_EnvModel _ _ _` (fn mth =>
      let val [_,env,m] = #2 (strip_comb (concl mth)) in
        if is_var env then tac (MATCH_MP (SPECL [env,m] st) mth) else NO_TAC
      end));

(* Lean: ConLeche.Model.quotLiftLaw  Model_BasisQuot.lean:2604 *)
Theorem CL_Model_quotLiftLaw:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (q:CL_Name) (x:CL_Name) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L <| consts := (CL_quotLiftA :: env.consts) ; tables := env.tables |> m2 ==>
          CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
          CL_Env_findQ env CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [x]) ==>
          CL_Verify_EqStored env ==>
          CL_Model_EqLaw L env m ==>
          m2 =
            CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotLiftA)
              (\(psi:CL_Name -> num). CL_Term_Term_const CL_Term_BConst_quotLift [psi CL_uN; psi CL_vN]) ==>
          (!(phi:CL_Name -> num).
             CL_Model_RecRuleLaw L <| consts := (CL_quotLiftA :: env.consts) ; tables := env.tables |> m2
               phi
               (CL_ConstantInfo_name CL_quotLiftA)
               (CL_ConstantInfo_toConstantVal CL_quotLiftA)
               5
               5
               F
               CL_Semantics_quotLiftRule)))
Proof
  rpt strip_tac >>
  qpat_x_assum `m2 = _` (assume_tac o CONV_RULE (REWR_CONV (GSYM markerTheory.Abbrev_def))) >>
  simp [CL_Model_RecRuleLaw_def, LESS_EQ_REFL] >>
  reverse conj_tac >-
    (conj_tac >- metis_tac [CL_Model_quotLiftExtra] >-
     metis_tac [CL_Model_quotLiftFit]) >>
  (* Read the right-hand side at the recursor's instantiated levels. *)
  qx_gen_tac `us` >> strip_tac >>
  `CL_Model_AcvalParamsAt
     <|consts := CL_quotLiftA::env.consts; tables := env.tables|> m2`
    by fs [CL_Model_AcvalParamsAt_def, CL_Model_EnvModel_def] >>
  `!ks vs d e. CL_Verify_denote m2
     <|consts := CL_quotLiftA::env.consts; tables := env.tables|> phi d
     (CL_Expr_instantiateLevelParams ks vs e) =
     CL_Verify_denote m2 <|consts := CL_quotLiftA::env.consts; tables := env.tables|>
       (CL_Level_substFn phi ks vs) d e`
    by metis_tac [CL_Model_denote_instLevels] >>
  qabbrev_tac `psi = CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_quotLiftA).levelParams us` >>
  `CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_vN] (CL_Verify_eqLp env) = psi CL_vN`
    by simp [CL_Model_substFn_one, CL_Level_eval_def] >>
  drule_all CL_Model_EqLaw_at >>
  disch_then (qspec_then `CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_vN]` strip_assume_tac) >>
  qpat_x_assum `CL_Level_substFn psi _ _ _ = psi CL_vN`
    (fn th => RULE_ASSUM_TAC (PURE_REWRITE_RULE [th])) >>
  qabbrev_tac `E = m CL_eqName (CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_param CL_vN])` >>
  qexists_tac `CL_Model_quotLiftRa E (psi CL_uN) (psi CL_vN)` >>
  conj_tac >-
    (qpat_x_assum `!ks vs d e. CL_Verify_denote m2 _ _ _ _ = _`
       (fn th => ONCE_REWRITE_TAC [th]) >>
     qpat_x_assum `Abbrev (psi = _)`
       (fn th => PURE_REWRITE_TAC [SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     qunabbrev_tac `m2` >> qunabbrev_tac `E` >>
     quotLift_read CL_Model_denote_quotLift_rhs irule >> simp []) >>
  conj_tac >-
    (quotLift_setlaw CL_Model_quotLiftRa_wellDenoted
       (qspecl_then [`E`,`psi CL_uN`,`psi CL_vN`] mp_tac) >> simp []) >>
  conj_tac >- simp [quotLift_rule_fields] >>
  (* Identify the constructor and evaluate its comparison levels. *)
  rpt gen_tac >> disch_tac >>
  `CL_Env_findQ <|consts := CL_quotLiftA::env.consts; tables := env.tables|> CL_quotMkName =
     SOME (CL_ConstantInfo_atLps CL_quotMkA [x])`
    by (qpat_assum `CL_Env_findQ env CL_quotMkName = _`
          (mp_tac o REWRITE_RULE [CL_Env_findQ_def]) >>
        simp [CL_Env_findQ_def, FIND_thm, quotLift_name_distinct]) >>
  qpat_x_assum `CL_Env_findQ _ CL_Semantics_quotLiftRule.ctor = _` mp_tac >>
  simp [quotLift_rule_fields, Once (CONJUNCT1 (SPEC_ALL quotLift_mk_lookup_parts))] >>
  strip_tac >> gvs [CONJUNCT2 (SPEC_ALL quotLift_mk_lookup_parts), quotLift_rule_fields] >>
  map_every qx_gen_tac [`usj`,`rho`,`xs`,`ys`,`TVa`,`TVja`,`restR`,`restC`] >>
  ntac 10 disch_tac >>
  fs [CL_recFireComparands_def, quotLift_rule_fields] >>
  qabbrev_tac `phiJ = CL_Level_substFn phi [x]
    [CL_Level_subst (CL_ConstantInfo_toConstantVal CL_quotLiftA).levelParams us (CL_Level_param CL_uN)]` >>
  `phiJ x = psi CL_uN` by
    simp [Abbr`phiJ`, Abbr`psi`, CL_Model_substFn_one, CL_Level_eval_subst, CL_Level_eval_def] >>
  `CL_Verify_denote m2 <|consts := CL_quotLiftA::env.consts; tables := env.tables|>
      psi 0 (CL_ConstantInfo_toConstantVal CL_quotLiftA).type =
      SOME (CL_Model_quotLiftTy E (psi CL_uN) (psi CL_vN))` by
    (qunabbrev_tac `m2` >> qunabbrev_tac `E` >>
     quotLift_read CL_Model_denote_quotLiftA_type irule >>
     simp [] >> metis_tac []) >>
  `CL_Verify_denote m2 <|consts := CL_quotLiftA::env.consts; tables := env.tables|>
      phiJ 0 (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x])).type =
      SOME (CL_Model_quotMkTy (phiJ x))` by
    (qunabbrev_tac `m2` >>
     quotLift_read CL_Model_denote_quotMkTyAt irule >>
     simp [quotLift_name_distinct] >> metis_tac []) >>
  `m2 (CL_ConstantInfo_name CL_quotLiftA) psi =
     CL_Term_Term_const CL_Term_BConst_quotLift [psi CL_uN; psi CL_vN]` by
    simp [Abbr`m2`, CL_Verify_acvalWith_self] >>
  `m2 CL_quotMkName phiJ =
     CL_Term_Term_const CL_Term_BConst_quotMk [psi CL_uN]` by
    (qpat_x_assum `phiJ x = psi CL_uN` (fn th => PURE_REWRITE_TAC [SYM th]) >>
     qunabbrev_tac `m2` >> simp [CL_Verify_acvalWith_ne, quotLift_name_distinct] >>
     quotLift_read CL_Model_quotMkLeafVal irule >> simp []) >>
  fs [] >>
  qpat_x_assum `LENGTH xs = 5`
    (foldr (fn (q,k) => Q.X_CHOOSE_THEN q k) SUBST_ALL_TAC [`x1`,`x2`,`x3`,`x4`,`x5`] o
     REWRITE_RULE [quotLift_spine_lengths]) >>
  qpat_x_assum `LENGTH ys = 3`
    (foldr (fn (q,k) => Q.X_CHOOSE_THEN q k) SUBST_ALL_TAC [`y1`,`y2`,`y3`] o
     REWRITE_RULE [quotLift_spine_lengths]) >>
  gvs [] >>
  (* Peel the constructor and recursor telescopes. *)
  qabbrev_tac `ctor = CL_Term_Term_mkAppN (CL_Term_Term_const CL_Term_BConst_quotMk [(psi CL_uN)]) [y1;y2;y3]` >>
  qpat_x_assum `CL_Model_TeleFitPA _ _ (CL_Model_quotMkTy _) _ _` mp_tac >>
  simp [CL_Model_quotMkTy_def, quotLift_fit_cons,
        List.nth (CONJUNCTS CL_Term_Term_inst_def,5),
        CL_Semantics_interp_sort, CL_Semantics_interp_inst0,
        CL_Model_interp_inst_cons1, CL_Model_quotRelTy_interp,
        CL_Semantics_interp_bvar, CL_Semantics_cons_def, quotLift_cons_num, GSYM ADD1] >>
  strip_tac >>
  qpat_x_assum `CL_Model_TeleFitPA _ _ (CL_Model_quotLiftTy _ _ _) _ _` mp_tac >>
  PURE_REWRITE_TAC [CL_Model_quotLiftTy_def] >>
  qabbrev_tac `FD = CL_Term_Term_pi (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 1)` >>
  simp [quotLift_fit_cons,
        List.nth (CONJUNCTS CL_Term_Term_inst_def,5),
        CL_Semantics_interp_sort, CL_Semantics_interp_inst0, CL_Model_quotRelTy_interp,
        CL_Model_interp_inst_cons1, CL_Model_interp_inst_cons2,
        CL_Model_interp_inst_cons3, CL_Model_interp_inst_cons4] >>
  simp [Abbr`FD`, CL_Semantics_interp_pi, CL_Semantics_interp_sort,
        CL_Semantics_interp_bvar, CL_Semantics_cons_def, quotLift_cons_num, GSYM ADD1] >>
  strip_tac >>
  `CL_SetTheory_IsTy L (CL_Semantics_interp L rho x1)` by metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
  `CL_Semantics_interp L (CL_Semantics_cons (CL_Semantics_interp L rho x4) (CL_Semantics_cons (CL_Semantics_interp L rho x3) (CL_Semantics_cons (CL_Semantics_interp L rho x2) (CL_Semantics_cons (CL_Semantics_interp L rho x1) rho)))) (CL_Model_quotLiftInvTy E) = (CL_SetModel_quotInvSpace L (CL_Semantics_interp L rho x1) (CL_Semantics_interp L rho x2) (CL_Semantics_interp L rho x4))` by
    (quotLift_setlaw CL_Model_quotLiftInvTy_data (qspecl_then [`E`, `(psi CL_vN)`,`(CL_Semantics_interp L rho x1)`,`(CL_Semantics_interp L rho x2)`,`(CL_Semantics_interp L rho x3)`,`(CL_Semantics_interp L rho x4)`,`rho`] mp_tac) >> simp []) >>
  `CL_Semantics_interp L (CL_Semantics_cons (CL_Semantics_interp L rho x5) (CL_Semantics_cons (CL_Semantics_interp L rho x4) (CL_Semantics_cons (CL_Semantics_interp L rho x3) (CL_Semantics_cons (CL_Semantics_interp L rho x2) (CL_Semantics_cons (CL_Semantics_interp L rho x1) rho)))))
      (CL_Model_quotApp (psi CL_uN) 4 3) = (CL_SetTheory_quotSet L (psi CL_uN) (CL_Semantics_interp L rho x1) (CL_Semantics_interp L rho x2))` by
    (quotLift_setlaw CL_Model_quotApp_data (qspecl_then [`(psi CL_uN)`,`4`,`3`,`(CL_Semantics_cons (CL_Semantics_interp L rho x5) (CL_Semantics_cons (CL_Semantics_interp L rho x4) (CL_Semantics_cons (CL_Semantics_interp L rho x3) (CL_Semantics_cons (CL_Semantics_interp L rho x2) (CL_Semantics_cons (CL_Semantics_interp L rho x1) rho)))))`,`(CL_Semantics_interp L rho x1)`,`(CL_Semantics_interp L rho x2)`] mp_tac) >> simp [CL_Semantics_cons_def, quotLift_cons_num, GSYM ADD1]) >>
  `L.Mem (CL_Semantics_interp L rho ctor) (CL_SetTheory_quotSet L (psi CL_uN) (CL_Semantics_interp L rho x1) (CL_Semantics_interp L rho x2))` by fs [] >>
  `(CL_Semantics_interp L rho ctor) = (CL_SetTheory_quotClass L (psi CL_uN) (CL_Semantics_interp L rho y1) (CL_Semantics_interp L rho y2) (CL_Semantics_interp L rho y3))` by
    simp [Abbr`ctor`, CL_Term_Term_mkAppN_def, CL_Semantics_interp_app,
          List.nth (CONJUNCTS CL_Semantics_interp_def,2), CL_SetModel_bval_def, quotLift_lv_num, CL_SetModel_quotMkV_app] >>
  fs [] >>
  (* The two parameter spines need not agree; class membership suffices. *)
  quotLift_setlaw CL_SetTheory_quotClass_of_mem_quotSet (qspecl_then [`(psi CL_uN)`,`(CL_Semantics_interp L rho x1)`,`(CL_Semantics_interp L rho x2)`,`(CL_Semantics_interp L rho y1)`,`(CL_Semantics_interp L rho y2)`,`(CL_Semantics_interp L rho y3)`] mp_tac) >> simp [] >> strip_tac >>
  `L.Mem (CL_Semantics_interp L rho x5) (CL_SetModel_quotInvSpace L (CL_Semantics_interp L rho x1) (CL_Semantics_interp L rho x2) (CL_Semantics_interp L rho x4))` by fs [] >>
  simp [CL_Term_Term_mkAppN_def] >>
  conj_tac >-
    simp [CL_Semantics_interp_app, List.nth (CONJUNCTS CL_Semantics_interp_def,2), CL_SetModel_bval_def,
          quotLift_lv_num,
          CL_Model_quotLiftV_fired, CL_Model_quotLiftRa_app] >>
  (* Transport well-denotedness through the six applications. *)
  rpt strip_tac >> fs [] >>
  quotLift_setlaw CL_Model_quotLiftRa_facts (qspecl_then [`E`,`(psi CL_uN)`,`(psi CL_vN)`] mp_tac) >>
  simp [CL_Model_quotLiftRaSpace_def] >> disch_then (qspec_then `rho` strip_assume_tac) >>
  quotLift_setlaw CL_Model_WellDenoted_app_fibre (qspecl_then [`rho`,`(CL_Model_quotLiftRa E (psi CL_uN) (psi CL_vN))`,`x1`,`(CL_SetTheory_univ L (psi CL_uN))`,
     `\a. CL_SetModel_piV L (CL_SetModel_relSpace L a) (\r. CL_SetModel_piV L (CL_SetTheory_univ L (psi CL_vN)) (\b. CL_SetModel_piV L (CL_SetModel_piV L a (\z. b)) (\f. CL_SetModel_piV L (CL_SetModel_quotInvSpace L a r f) (\h. CL_SetModel_piV L a (\q. b)))))`] mp_tac) >>
  simp [CL_SetTheory_IsTy_univ, CL_Model_IsTy_relSpace, CL_SetModel_IsTy_piV,
        CL_SetModel_quotInvSpace_def] >> strip_tac >>
  quotLift_setlaw CL_Model_WellDenoted_app_fibre (qspecl_then [`rho`,`(CL_Term_Term_app (CL_Model_quotLiftRa E (psi CL_uN) (psi CL_vN)) x1)`,`x2`,`(CL_SetModel_relSpace L (CL_Semantics_interp L rho x1))`,
     `\r. CL_SetModel_piV L (CL_SetTheory_univ L (psi CL_vN)) (\b. CL_SetModel_piV L (CL_SetModel_piV L (CL_Semantics_interp L rho x1) (\z. b)) (\f. CL_SetModel_piV L (CL_SetModel_quotInvSpace L (CL_Semantics_interp L rho x1) r f) (\h. CL_SetModel_piV L (CL_Semantics_interp L rho x1) (\q. b))))`] mp_tac) >>
  simp [CL_SetTheory_IsTy_univ, CL_Model_IsTy_relSpace, CL_SetModel_IsTy_piV,
        CL_SetModel_quotInvSpace_def] >> strip_tac >>
  quotLift_setlaw CL_Model_WellDenoted_app_fibre (qspecl_then [`rho`,`(CL_Term_Term_app (CL_Term_Term_app (CL_Model_quotLiftRa E (psi CL_uN) (psi CL_vN)) x1) x2)`,`x3`,`(CL_SetTheory_univ L (psi CL_vN))`,
     `\b. CL_SetModel_piV L (CL_SetModel_piV L (CL_Semantics_interp L rho x1) (\z. b)) (\f. CL_SetModel_piV L (CL_SetModel_quotInvSpace L (CL_Semantics_interp L rho x1) (CL_Semantics_interp L rho x2) f) (\h. CL_SetModel_piV L (CL_Semantics_interp L rho x1) (\q. b)))`] mp_tac) >>
  simp [CL_SetTheory_IsTy_univ, CL_Model_IsTy_relSpace, CL_SetModel_IsTy_piV,
        CL_SetModel_quotInvSpace_def] >> strip_tac >>
  quotLift_setlaw CL_Model_WellDenoted_app_fibre (qspecl_then [`rho`,`(CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app (CL_Model_quotLiftRa E (psi CL_uN) (psi CL_vN)) x1) x2) x3)`,`x4`,`(CL_SetModel_piV L (CL_Semantics_interp L rho x1) (\z. (CL_Semantics_interp L rho x3)))`,
     `\f. CL_SetModel_piV L (CL_SetModel_quotInvSpace L (CL_Semantics_interp L rho x1) (CL_Semantics_interp L rho x2) f) (\h. CL_SetModel_piV L (CL_Semantics_interp L rho x1) (\q. (CL_Semantics_interp L rho x3)))`] mp_tac) >>
  simp [CL_SetTheory_IsTy_univ, CL_Model_IsTy_relSpace, CL_SetModel_IsTy_piV,
        CL_SetModel_quotInvSpace_def] >> strip_tac >>
  quotLift_setlaw CL_Model_WellDenoted_app_fibre (qspecl_then [`rho`,`(CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app (CL_Model_quotLiftRa E (psi CL_uN) (psi CL_vN)) x1) x2) x3) x4)`,`x5`,`(CL_SetModel_quotInvSpace L (CL_Semantics_interp L rho x1) (CL_Semantics_interp L rho x2) (CL_Semantics_interp L rho x4))`,
     `\h. CL_SetModel_piV L (CL_Semantics_interp L rho x1) (\q. (CL_Semantics_interp L rho x3))`] mp_tac) >>
  simp [CL_SetTheory_IsTy_univ, CL_Model_IsTy_relSpace, CL_SetModel_IsTy_piV,
        CL_SetModel_quotInvSpace_def] >> strip_tac >>
  quotLift_setlaw CL_Model_WellDenoted_app_fibre (qspecl_then [`rho`,`(CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app (CL_Model_quotLiftRa E (psi CL_uN) (psi CL_vN)) x1) x2) x3) x4) x5)`,`y3`,`(CL_Semantics_interp L rho x1)`,
     `\q. (CL_Semantics_interp L rho x3)`] mp_tac) >>
  simp [CL_SetTheory_IsTy_univ, CL_Model_IsTy_relSpace, CL_SetModel_IsTy_piV,
        CL_SetModel_quotInvSpace_def]
QED
