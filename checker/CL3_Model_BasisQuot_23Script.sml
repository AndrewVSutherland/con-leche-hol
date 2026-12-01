Theory CL3_Model_BasisQuot_23
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Model_Env_Laws CLT_Kernel_Basis_Quot CLT_Kernel_Env CLT_Term_Syntax CLT_Verify_Denote_OpenVars
  CL_Model_Rules_RedSoundKit_4 CLT_SetModel_Value CLT_Kernel_Basis CLT_Kernel_Basis_Builder CLT_Kernel_Expr
  CLT_Kernel_Level CL_Verify_Level_1 CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CL_Semantics_Interp_1 CLT_Term_Const CL_Model_Rules_RedSoundKit_3
  CLT_Semantics_WellDenoted CLT_Kernel_CoreDefs CLT_SetTheory_Derive_Quot CLT_Kernel_Basis_Names
  CLT_Kernel_ExprOps CLT_Verify_EnvPreds CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Kernel_Inductives_IotaEq
  CLT_Verify_Level CLT_Verify_Denote CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3
  CL3_SetModel_Value_4 CL3_Semantics_BasisRules_1 CL3_Verify_Denote_Pinned_1 CL3_Model_Levels_1
  CL3_Model_Levels_2 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Model_Env_Laws_1
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_SetTheory_Derive_Quot_1 CL3_Model_BasisQuot_1
  CL3_Model_BasisQuot_2 CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6
  CL3_Model_BasisQuot_7 CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9 CL3_Model_BasisQuot_10
  CL3_Model_BasisQuot_11 CL3_Model_BasisQuot_12 CL3_Model_BasisQuot_13 CL3_Model_BasisQuot_14
  CL3_Model_BasisQuot_15 CL3_Model_BasisQuot_16 CL3_Model_BasisQuot_17 CL3_Model_BasisQuot_18
  CL3_Model_BasisQuot_19 CL3_Model_BasisQuot_20 CL3_Model_BasisQuot_21 CL3_Model_BasisQuot_22 CLT_Prelude CL_EvalLemmas
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem ql_shapes[local]:
  (CL_ConstantInfo_name CL_quotLiftA = CL_quotLiftName) /\
  ((CL_ConstantInfo_toConstantVal CL_quotLiftA).levelParams = [CL_uN;CL_vN]) /\
  (!x. CL_ConstantInfo_atLps CL_quotMkA [x] =
       CL_ConstantInfo_ctorInfo
        (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x])) 2 1 CL_quotName) /\
  (!x. (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x])).levelParams = [x]) /\
  (CL_Semantics_quotLiftRule.ctor = CL_quotMkName) /\
  (CL_Semantics_quotLiftRule.nfields = 1) /\
  (CL_Semantics_quotLiftRule.fire = CL_RecRuleFire_levels [CL_Level_param CL_uN]) /\
  CL_quotLiftName <> CL_quotMkName /\ CL_quotMkName <> CL_quotLiftName /\ CL_quotLiftName <> CL_quotName
Proof
  simp [CL_quotLiftA_def, CL_quotMkA_def, CL_ConstantInfo_atLps_def, CL_ConstantVal_atLps_def,
        CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def,
        CL_BasisDSL_uN_def, CL_BasisDSL_vN_def, CL_BasisDSL_bn_def, CL_uN_def, CL_vN_def,
        CL_Semantics_quotLiftRule_def, CL_quotLiftName_def, CL_quotMkName_def, CL_quotName_def, CL_Str_11]
QED

Theorem ql_lookup[local]:
  !env. CL_Env_findQ <|consts := CL_quotLiftA :: env.consts; tables := env.tables|> CL_quotMkName =
        CL_Env_findQ env CL_quotMkName
Proof
  Cases >> simp [CL_Env_findQ_cons, List.nth (CONJUNCTS ql_shapes,0), List.nth (CONJUNCTS ql_shapes,7)]
  >> AP_THM_TAC >> AP_TERM_TAC >> simp [CL_Env_component_equality]
QED

Theorem ql_denote[local]:
  CL_Model_EnvModel L env m ==>
  CL_Verify_denote m env phi d (CL_Expr_instantiateLevelParams ks us e) =
  CL_Verify_denote m env (CL_Level_substFn phi ks us) d e
Proof
  strip_tac >> irule CL_Model_denote_instLevels >>
  fs [CL_Model_AcvalParamsAt_def, CL_Model_EnvModel_def]
QED

val ql_nums = map numLib.num_CONV [``1:num``, ``2:num``, ``3:num``, ``4:num``, ``5:num``, ``6:num``];

Theorem ql_motive[local]:
  CL_Expr_stripPis 5
    (CL_Expr_instantiateLevelParams [CL_uN;CL_vN] us
     (CL_ConstantInfo_toConstantVal CL_quotLiftA).type) = SOME (pre,rest) /\
  CL_Expr_stripPis 1 rest = SOME (idx,body) /\
  CL_motiveLevelQ pre 0 body = SOME u ==>
  CL_Level_eval phi u = CL_Level_substFn phi [CL_uN;CL_vN] us CL_vN
Proof
  CONV_TAC (LAND_CONV (LAND_CONV (LAND_CONV computeLib.EVAL_CONV))) >>
  strip_tac >> gvs [] >>
  qpat_x_assum `CL_Expr_stripPis _ _ = _` (strip_assume_tac o CONV_RULE (LAND_CONV computeLib.EVAL_CONV)) >>
  gvs [] >>
  qpat_x_assum `CL_motiveLevelQ _ _ _ = _` (strip_assume_tac o CONV_RULE (LAND_CONV computeLib.EVAL_CONV)) >>
  gvs [CL_Level_eval_subst_go, computeLib.EVAL_CONV ``CL_uN``, computeLib.EVAL_CONV ``CL_vN``]
QED

Theorem ql_tele_cons[local]:
  CL_Model_TeleFit L rho (CL_Term_Term_pi A B) (a::ass) rest <=>
  L.Mem a (CL_Semantics_interp L rho A) /\
  CL_Model_TeleFit L (CL_Semantics_cons a rho) B ass rest
Proof
  simp [Once CL_Model_TeleFit_cases]
QED

Theorem ql_tele_nil[local]:
  CL_Model_TeleFit L rho TT [] rest <=> rest = CL_Semantics_interp L rho TT
Proof
  simp [Once CL_Model_TeleFit_cases]
QED

val ql_cons = map (fn th => SIMP_RULE std_ss [CL_Semantics_cons_def]
  (AP_TERM ``CL_Semantics_cons (a:'V) (rho:num -> 'V)`` th)) (List.take (ql_nums,4));
val ql_sem = [ql_tele_cons, ql_tele_nil, CL_Semantics_interp_def,
              CL_Semantics_cons_def, CL_Model_quotRelTy_interp] @ ql_cons;

Theorem ql_pichains[local]:
  CL_Model_Rules_PiChain 5 (CL_Model_quotLiftTy E u v) /\
  CL_Model_Rules_PiChain 6 (CL_Model_quotLiftTy E u v) /\
  CL_Model_Rules_PiChain 2 (CL_Model_quotMkTy u) /\
  CL_Model_Rules_PiChain 3 (CL_Model_quotMkTy u)
Proof
  EVAL_TAC
QED

Theorem ql_prefix[local]:
  CL_SetTheory L /\
  CL_Model_TeleFitPA L rho (CL_Model_quotLiftTy E u v) [x1;x2;x3;x4;x5] mid ==>
  CL_Model_TeleFit L rho (CL_Model_quotLiftTy E u v)
    (MAP (CL_Semantics_interp L rho) [x1;x2;x3;x4;x5]) (CL_Semantics_interp L rho mid)
Proof
  strip_tac >> irule CL_Model_Rules_teleFit_of_teleFitPA >>
  simp [ql_pichains]
QED

Theorem ql_mk_prefix[local]:
  CL_SetTheory L /\
  L.Mem (CL_Semantics_interp L rho p1) (CL_SetTheory_univ L u) /\
  L.Mem (CL_Semantics_interp L rho p2) (CL_SetModel_relSpace L (CL_Semantics_interp L rho p1)) ==>
  ?r. CL_Model_TeleFitPA L rho (CL_Model_quotMkTy u) [p1;p2] r
Proof
  strip_tac >> irule CL_Model_Rules_teleFitPA_of_teleFit >>
  simp [ql_pichains] >>
  simp (CL_Model_quotMkTy_def :: ql_sem)
QED

Theorem ql_mk_field[local]:
  CL_SetTheory L /\
  CL_Model_TeleFitPA L rho (CL_Model_quotMkTy u) [p1;p2;a] rest ==>
  L.Mem (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho p1)
Proof
  strip_tac >>
  `CL_Model_TeleFit L rho (CL_Model_quotMkTy u)
    (MAP (CL_Semantics_interp L rho) [p1;p2;a]) (CL_Semantics_interp L rho rest)` by
    (irule CL_Model_Rules_teleFit_of_teleFitPA >>
     simp [ql_pichains]) >>
  fs (CL_Model_quotMkTy_def :: ql_sem)
QED

Theorem ql_finish[local]:
  CL_SetTheory L /\
  CL_Model_TeleFit L rho (CL_Model_quotLiftTy E u v)
    (MAP (CL_Semantics_interp L rho) [x1;x2;x3;x4;x5;a]) (CL_Semantics_interp L rho x3) /\
  L.Mem (CL_Semantics_interp L rho x3) (CL_SetTheory_univ L v) ==>
  ?rest. CL_Model_TeleFitPA L rho (CL_Model_quotLiftTy E u v) [x1;x2;x3;x4;x5;a] rest /\
    L.Mem (CL_Semantics_interp L rho rest) (CL_SetTheory_univ L v)
Proof
  strip_tac >>
  `CL_Model_Rules_PiChain (LENGTH [x1;x2;x3;x4;x5;a]) (CL_Model_quotLiftTy E u v)` by
    simp [ql_pichains] >>
  drule_all CL_Model_Rules_teleFitPA_of_teleFit >> strip_tac >>
  qexists_tac `resta` >> simp [] >>
  `CL_Model_TeleFit L rho (CL_Model_quotLiftTy E u v)
    (MAP (CL_Semantics_interp L rho) [x1;x2;x3;x4;x5;a]) (CL_Semantics_interp L rho resta)` by
    (irule CL_Model_Rules_teleFit_of_teleFitPA >> simp []) >>
  metis_tac [CL_Model_TeleFit_rest_unique]
QED

Theorem ql_lengths[local]:
  (LENGTH xs = 5 <=> ?x1 x2 x3 x4 x5. xs = [x1;x2;x3;x4;x5]) /\
  (LENGTH ps = 2 <=> ?p1 p2. ps = [p1;p2]) /\
  (LENGTH fs = 1 <=> ?a. fs = [a])
Proof
  REWRITE_TAC ql_nums >> simp_tac std_ss [LENGTH_EQ_NUM] >> metis_tac []
QED

Theorem ql_getD[local]:
  CL_List_getD (a::xs) 0 d = a /\ CL_List_getD (a::b::xs) 1 d = b
Proof
  EVAL_TAC
QED

Theorem ql_comparand[local]:
  CL_Level_substFn phi [x] usj =
    CL_Level_substFn phi [x] [CL_Level_subst [CL_uN;CL_vN] us (CL_Level_param CL_uN)] ==>
  CL_Level_substFn phi [x] usj x = CL_Level_substFn phi [CL_uN;CL_vN] us CL_uN
Proof
  disch_then (mp_tac o C AP_THM ``x:CL_Name``) >>
  simp [CL_Model_substFn_one, CL_Level_eval_subst, CL_Level_eval_def]
QED

Theorem ql_read_lift[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) /\
  CL_Verify_EqStored env /\
  CL_Model_EnvModel L <|consts := CL_quotLiftA :: env.consts; tables := env.tables|> m2 /\
  m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotLiftA)
      (\psi. CL_Term_Term_const CL_Term_BConst_quotLift [psi CL_uN;psi CL_vN]) ==>
  CL_Verify_denote m2 <|consts := CL_quotLiftA :: env.consts; tables := env.tables|> phi 0
    (CL_Expr_instantiateLevelParams [CL_uN;CL_vN] us (CL_ConstantInfo_toConstantVal CL_quotLiftA).type) =
  SOME (CL_Model_quotLiftTy
    (m CL_eqName (CL_Level_substFn (CL_Level_substFn phi [CL_uN;CL_vN] us)
                               [CL_Verify_eqLp env] [CL_Level_param CL_vN]))
    (CL_Level_substFn phi [CL_uN;CL_vN] us CL_uN) (CL_Level_substFn phi [CL_uN;CL_vN] us CL_vN))
Proof
  strip_tac >>
  qpat_x_assum `CL_Model_EnvModel L _ m2` (fn th => REWRITE_TAC [MATCH_MP ql_denote th]) >>
  asm_simp_tac std_ss [] >> metis_tac [CL_Model_denote_quotLiftA_type]
QED

Theorem ql_read_mk[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) /\
  CL_Model_EnvModel L <|consts := CL_quotLiftA :: env.consts; tables := env.tables|> m2 /\
  m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotLiftA)
      (\psi. CL_Term_Term_const CL_Term_BConst_quotLift [psi CL_uN;psi CL_vN]) ==>
  CL_Verify_denote m2 <|consts := CL_quotLiftA :: env.consts; tables := env.tables|> phi 0
    (CL_Expr_instantiateLevelParams [x] usj
      (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x])).type) =
  SOME (CL_Model_quotMkTy (CL_Level_substFn phi [x] usj x))
Proof
  strip_tac >>
  qpat_x_assum `CL_Model_EnvModel L _ m2` (fn th => REWRITE_TAC [MATCH_MP ql_denote th]) >>
  asm_simp_tac std_ss [] >>
  qpat_x_assum `CL_SetTheory L` (irule o MATCH_MP CL_Model_denote_quotMkTyAt) >>
  simp [List.nth (CONJUNCTS ql_shapes,0), List.nth (CONJUNCTS ql_shapes,9)] >>
  qexists_tac `q` >> simp []
QED

(* Lean: ConLeche.Model.quotLiftFit  Model_BasisQuot.lean:2461 *)
Theorem CL_Model_quotLiftFit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (q:CL_Name) (x:CL_Name) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L <| consts := (CL_quotLiftA :: env.consts) ; tables := env.tables |> m2 ==>
          CL_Env_findQ env CL_quotName = SOME (CL_ConstantInfo_atLps CL_quotA [q]) ==>
          CL_Env_findQ env CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [x]) ==>
          CL_Verify_EqStored env ==>
          m2 =
            CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotLiftA)
              (\(psi:CL_Name -> num). CL_Term_Term_const CL_Term_BConst_quotLift [psi CL_uN; psi CL_vN]) ==>
          (!(phi:CL_Name -> num).
             CL_Model_RecRuleFit L <| consts := (CL_quotLiftA :: env.consts) ; tables := env.tables |> m2
               phi
               (CL_ConstantInfo_toConstantVal CL_quotLiftA)
               5
               5
               CL_Semantics_quotLiftRule)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  let val qls = LIST_CONJ (List.take (CONJUNCTS ql_shapes,2) @ List.drop (CONJUNCTS ql_shapes,3)) in
  simp_tac (srw_ss()) [CL_Model_RecRuleFit_def, ql_lookup, CL_Model_RecRuleLevels_def, qls] >>
  `!cvj cnP cnF iT. CL_Env_findQ env CL_quotMkName = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) <=>
    cvj = CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x]) /\
    cnP = 2 /\ cnF = 1 /\ iT = CL_quotName` by
    (rpt gen_tac >>
     qpat_x_assum `CL_Env_findQ env CL_quotMkName = _`
       (fn th => simp_tac (srw_ss())
         [TRANS th (AP_TERM ``SOME:CL_ConstantInfo -> CL_ConstantInfo option``
           (SPEC ``x:CL_Name`` (List.nth (CONJUNCTS ql_shapes,2))))]) >>
     metis_tac []) >>
  qpat_x_assum `!cvj cnP cnF iT. _` (fn th => simp_tac std_ss [th]) >>
  simp_tac (srw_ss()) [qls, CL_recFireLevelCount_def, CL_recFireComparands_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Level_substFn phi [x] usj x = CL_Level_substFn phi [CL_uN;CL_vN] us CL_uN` by
    (irule ql_comparand >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `u0 = CL_Level_substFn phi [CL_uN;CL_vN] us CL_uN` >>
  qabbrev_tac `v0 = CL_Level_substFn phi [CL_uN;CL_vN] us CL_vN` >>
  qabbrev_tac `E = m CL_eqName (CL_Level_substFn (CL_Level_substFn phi [CL_uN;CL_vN] us)
                              [CL_Verify_eqLp env] [CL_Level_param CL_vN])` >>
  `TVa = CL_Model_quotLiftTy E u0 v0` by
    (unabbrev_all_tac >> metis_tac [ql_read_lift, optionTheory.SOME_11]) >>
  `TVja = CL_Model_quotMkTy u0` by metis_tac [ql_read_mk, optionTheory.SOME_11] >>
  qpat_x_assum `TVa = _` SUBST_ALL_TAC >> qpat_x_assum `TVja = _` SUBST_ALL_TAC >>
  qpat_x_assum `LENGTH xs = _` (strip_assume_tac o REWRITE_RULE [ql_lengths]) >>
  qpat_x_assum `CL_Model_RuleParamsRead _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [CL_Model_RuleParamsRead_def, qls]) >>
  qpat_x_assum `LENGTH ps = _` (strip_assume_tac o REWRITE_RULE [ql_lengths]) >>
  qpat_x_assum `xs = _` SUBST_ALL_TAC >> qpat_x_assum `ps = _` SUBST_ALL_TAC >>
  `CL_Semantics_interp L rho p1 = CL_Semantics_interp L rho x1 /\
   CL_Semantics_interp L rho p2 = CL_Semantics_interp L rho x2` by
    (qpat_x_assum `!i. i < 2 ==> _` (fn th => mp_tac (SPEC ``0:num`` th) >> mp_tac (SPEC ``1:num`` th)) >>
     simp [ql_getD]) >>
  `CL_Model_TeleFit L rho (CL_Model_quotLiftTy E u0 v0)
    (MAP (CL_Semantics_interp L rho) [x1;x2;x3;x4;x5]) (CL_Semantics_interp L rho mid)` by
    (irule ql_prefix >> simp []) >>
  qpat_x_assum `CL_Model_TeleFit L rho _ _ _` mp_tac >>
  asm_simp_tac (srw_ss()) (CL_Model_quotLiftTy_def :: ql_sem) >> strip_tac >>
  conj_tac >- (rpt strip_tac >> irule ql_mk_prefix >> simp []) >>
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `LENGTH fs = _` (strip_assume_tac o REWRITE_RULE [ql_lengths]) >>
  TRY (qpat_x_assum `LENGTH is = 0` (SUBST_ALL_TAC o REWRITE_RULE [LENGTH_EQ_NUM])) >>
  qpat_x_assum `fs = _` SUBST_ALL_TAC >>
  fs [APPEND] >>
  `L.Mem (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho x1)` by
    (qpat_x_assum `CL_Model_TeleFitPA L rho _ [p1;p2;a] restC` mp_tac >>
     strip_tac >> drule_at Any ql_mk_field >> simp []) >>
  qabbrev_tac `maj = CL_Term_Term_mkAppN (m2 CL_quotMkName (CL_Level_substFn phi [x] usj)) [p1;p2;a]` >>
  `CL_Semantics_interp L rho maj = CL_SetTheory_quotClass L u0
      (CL_Semantics_interp L rho x1) (CL_Semantics_interp L rho x2) (CL_Semantics_interp L rho a)` by
    (qunabbrev_tac `maj` >>
     `m2 CL_quotMkName (CL_Level_substFn phi [x] usj) = CL_Term_Term_const CL_Term_BConst_quotMk [u0]` by
       (asm_simp_tac std_ss [qls, CL_Verify_acvalWith_def, COND_CLAUSES] >>
        metis_tac [CL_Model_quotMkLeafVal]) >>
     simp [CL_Term_Term_mkAppN_def, CL_Semantics_interp_def, CL_SetModel_bval_def,
           CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_THM] >>
     irule CL_SetModel_quotMkV_app >> simp []) >>
  `CL_Model_TeleFit L rho (CL_Model_quotLiftTy E u0 v0)
    (MAP (CL_Semantics_interp L rho) [x1;x2;x3;x4;x5;maj]) (CL_Semantics_interp L rho x3)` by
    (simp (CL_Model_quotLiftTy_def :: ql_sem) >>
     qmatch_goalsub_abbrev_tac `CL_Semantics_interp L rr (CL_Model_quotApp u0 4 3)` >>
     `CL_Semantics_interp L rr (CL_Model_quotApp u0 4 3) = CL_SetTheory_quotSet L u0
        (CL_Semantics_interp L rho x1) (CL_Semantics_interp L rho x2)` by
       (sg `rr 4 = CL_Semantics_interp L rho x1 /\ rr 3 = CL_Semantics_interp L rho x2`
          >- (qunabbrev_tac `rr` >> simp (CL_Semantics_cons_def :: ql_cons)) >> metis_tac [CL_Model_quotApp_data]) >>
     simp [] >> irule CL_SetTheory_quotClass_mem >> simp []) >>
  `?restR. CL_Model_TeleFitPA L rho (CL_Model_quotLiftTy E u0 v0) [x1;x2;x3;x4;x5;maj] restR /\
      L.Mem (CL_Semantics_interp L rho restR) (CL_SetTheory_univ L v0)` by
    (irule ql_finish >> simp []) >>
  qexists_tac `restR` >> conj_tac
  >- (qpat_x_assum `CL_Model_TeleFitPA L rho _ [x1;x2;x3;x4;x5;maj] restR` mp_tac >>
      qunabbrev_tac `maj` >> asm_simp_tac std_ss [CL_Model_quotLiftTy_def]) >>
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Level_eval phi u = v0` by (qunabbrev_tac `v0` >> metis_tac [ql_motive]) >> simp [] end
QED
