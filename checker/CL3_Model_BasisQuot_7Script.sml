Theory CL3_Model_BasisQuot_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Basis_Quot CLT_Kernel_Env CLT_Term_Syntax CLT_Verify_Denote_OpenVars CLT_SetModel_Value
  CLT_Kernel_Basis CLT_Kernel_Basis_Builder CLT_Kernel_Expr CLT_SetTheory_Derive_Pt CLT_Kernel_Level
  CL_Semantics_Kit_1 CL_Verify_Level_1 CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CL_Semantics_Interp_1 CLT_Model_Env_Laws CLT_Semantics_WellDenoted CLT_Kernel_CoreDefs
  CLT_SetTheory_Derive_Quot CLT_Kernel_Basis_Names CLT_Kernel_ExprOps CLT_Term_Subst CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Verify_Level CLT_Verify_EnvPreds CLT_Verify_Denote CL3_Semantics_BasisRules_1
  CL3_Model_Levels_1 CL3_Model_Levels_2 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2
  CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem qi_fit[local]:
  CL_Model_TeleFitPA L rho (CL_Term_Term_pi A B) (a::xs) rest <=>
  L.Mem (CL_Semantics_interp L rho a) (CL_Semantics_interp L rho A) /\
  CL_Model_TeleFitPA L rho (CL_Term_Term_inst B a 0) xs rest
Proof
  simp [Once CL_Model_TeleFitPA_cases]
QED

Theorem qi_peel[local]:
  CL_SetTheory L /\ LENGTH xs = 4 /\
  CL_Model_TeleFitPA L rho (CL_Model_quotIndTy u) (xs ++ [a]) rest ==>
  ?x1 x2. MEM x1 xs /\ MEM x2 xs /\
    L.Mem (CL_Semantics_interp L rho x1) (CL_SetTheory_univ L u) /\
    L.Mem (CL_Semantics_interp L rho x2) (CL_SetModel_relSpace L (CL_Semantics_interp L rho x1)) /\
    L.Mem (CL_Semantics_interp L rho a)
      (CL_SetTheory_quotSet L u (CL_Semantics_interp L rho x1) (CL_Semantics_interp L rho x2))
Proof
  rw [LENGTH_EQ_NUM_compute] >>
  fs [CL_Model_quotIndTy_def, qi_fit, CL_Term_Term_inst_def] >>
  qpat_x_assum `CL_SetTheory L` (fn h => assume_tac h >> fs
    (map (fn th => MATCH_MP th h)
      [SIMP_RULE pure_ss [GSYM RIGHT_FORALL_IMP_THM] CL_Semantics_interp_sort,
       SIMP_RULE pure_ss [GSYM RIGHT_FORALL_IMP_THM] CL_Semantics_interp_inst0,
       CL_Model_interp_inst_cons1, CL_Model_interp_inst_cons2,
       CL_Model_interp_inst_cons3, CL_Model_quotRelTy_interp])) >>
  qmatch_asmsub_abbrev_tac `CL_Semantics_interp L (CL_Semantics_cons v4
     (CL_Semantics_cons v3 (CL_Semantics_cons v2 (CL_Semantics_cons v1 rho))))
     (CL_Model_quotApp u 3 2)` >>
  `CL_Semantics_interp L (CL_Semantics_cons v4
     (CL_Semantics_cons v3 (CL_Semantics_cons v2 (CL_Semantics_cons v1 rho))))
     (CL_Model_quotApp u 3 2) = CL_SetTheory_quotSet L u v1 v2` by
    (qpat_x_assum `CL_SetTheory L` (fn h =>
       mp_tac (Q.SPECL [`u`, `3`, `2`,
          `CL_Semantics_cons v4 (CL_Semantics_cons v3 (CL_Semantics_cons v2 (CL_Semantics_cons v1 rho)))`,
          `v1`, `v2`] (MATCH_MP CL_Model_quotApp_data h))) >>
     PURE_REWRITE_TAC [numLib.num_CONV ``3:num``, numLib.num_CONV ``2:num``,
       numLib.num_CONV ``1:num``, CL_Semantics_cons_def] >>
     asm_simp_tac std_ss []) >>
  gvs [Abbr`v1`, Abbr`v2`, Abbr`v3`, Abbr`v4`] >> metis_tac []
QED

Theorem qi_len3[local]:
  LENGTH ys = 3 ==> ?y1 y2 y3. ys = [y1;y2;y3]
Proof
  rw [LENGTH_EQ_NUM_compute]
QED

Theorem qi_mk_shape[local]:
  CL_ConstantInfo_atLps CL_quotMkA [x] =
    CL_ConstantInfo_ctorInfo (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x])) 2 1 CL_quotName /\
  (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x])).levelParams = [x] /\
  IS_SOME (CL_Expr_stripPis 3 (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x])).type)
Proof
  simp [CL_ConstantInfo_atLps_def, CL_ConstantInfo_toConstantVal_def,
    CL_quotMkA_def, CL_ConstantVal_atLps_def, CL_BasisDSL_piI_def, CL_BasisDSL_pi_def,
    CL_Expr_instantiateLevelParams_def] >>
  PURE_REWRITE_TAC [numLib.num_CONV ``3:num``, numLib.num_CONV ``2:num``,
    numLib.num_CONV ``1:num``, CL_Expr_stripPis_def] >> simp []
QED

Theorem qi_names[local]:
  CL_ConstantInfo_name CL_quotIndA <> CL_quotName /\
  CL_ConstantInfo_name CL_quotIndA <> CL_quotMkName
Proof
  EVAL_TAC
QED

Theorem qi_comparand[local]:
  FST (CL_recFireComparands CL_Semantics_quotIndRule 2 ks us [x] [] 4) =
    [CL_Level_subst ks us (CL_Level_param CL_uN)] /\
  CL_Semantics_quotIndRule.ctor = CL_quotMkName /\
  CL_Semantics_quotIndRule.nfields = 1
Proof
  simp [CL_recFireComparands_def, CL_Semantics_quotIndRule_def]
QED

(* Lean: ConLeche.Model.quotIndExtra  Model_BasisQuot.lean:881 *)
Theorem CL_Model_quotIndExtra:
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
             CL_Model_RecRuleExtra L <| consts := (CL_quotIndA :: env.consts) ; tables := env.tables |> m2
               phi
               (CL_ConstantInfo_name CL_quotIndA)
               (CL_ConstantInfo_toConstantVal CL_quotIndA)
               4
               4
               F
               CL_Semantics_quotIndRule)))
Proof
  rpt strip_tac >>
  `CL_Model_AcvalParamsAt <|consts := CL_quotIndA :: env.consts; tables := env.tables|> m2` by
    fs [CL_Model_AcvalParamsAt_def, CL_Model_EnvModel_def] >>
  `CL_Env_findQ <|consts := CL_quotIndA :: env.consts; tables := env.tables|> CL_quotName =
    SOME (CL_ConstantInfo_atLps CL_quotA [q])` by
    fs [CL_Env_findQ_def, FIND_thm, qi_names] >>
  `CL_Env_findQ <|consts := CL_quotIndA :: env.consts; tables := env.tables|> CL_quotMkName =
    SOME (CL_ConstantInfo_atLps CL_quotMkA [x])` by
    fs [CL_Env_findQ_def, FIND_thm, qi_names] >>
  `!psi. m2 CL_quotMkName psi = CL_Term_Term_const CL_Term_BConst_quotMk [psi x]` by
    (gen_tac >>
     `CL_quotMkName <> CL_ConstantInfo_name CL_quotIndA` by metis_tac [qi_names] >>
     qpat_x_assum `m2 = _` (fn th => ONCE_REWRITE_TAC [th]) >>
     simp [CL_Verify_acvalWith_ne] >> metis_tac [CL_Model_quotMkLeafVal]) >>
  `!usj. CL_Verify_denote m2 <|consts := CL_quotIndA :: env.consts; tables := env.tables|> phi 0
      (CL_Expr_instantiateLevelParams [x] usj (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x])).type) =
      SOME (CL_Model_quotMkTy (CL_Level_substFn phi [x] usj x))` by
    (gen_tac >>
     qpat_x_assum `CL_Model_AcvalParamsAt _ m2` (fn h => PURE_REWRITE_TAC [MATCH_MP CL_Model_denote_instLevels h]) >>
     qpat_x_assum `m2 = _` (fn th => ONCE_REWRITE_TAC [th]) >>
     metis_tac [CL_Model_denote_quotMkTyAt, qi_names]) >>
  SIMP_TAC (srw_ss()) [CL_Model_RecRuleExtra_def, qi_comparand] >>
  gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  `TVa = CL_Model_quotIndTy (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_quotIndA).levelParams us CL_uN)` by
    (qpat_x_assum `CL_Verify_denote m2 _ _ _ _ = SOME TVa` mp_tac >>
     qpat_x_assum `CL_Model_AcvalParamsAt _ m2` (fn h => PURE_REWRITE_TAC [MATCH_MP CL_Model_denote_instLevels h]) >>
     qpat_x_assum `m2 = _` (fn th => ONCE_REWRITE_TAC [th]) >>
     `CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_quotIndA)
         (\psi. CL_Term_Term_const CL_Term_BConst_quotInd [psi CL_uN]))
       <|consts := CL_quotIndA :: env.consts; tables := env.tables|>
       (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_quotIndA).levelParams us) 0
       (CL_ConstantInfo_toConstantVal CL_quotIndA).type =
       SOME (CL_Model_quotIndTy (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_quotIndA).levelParams us CL_uN))` by
       metis_tac [CL_Model_denote_quotIndA_type] >> simp []) >>
  qpat_x_assum `TVa = _` SUBST_ALL_TAC >>
  rpt gen_tac >> disch_tac >>
  qpat_x_assum `CL_Env_findQ _ CL_quotMkName = SOME (CL_ConstantInfo_ctorInfo _ _ _ _)` mp_tac >>
  qpat_x_assum `CL_Env_findQ _ CL_quotMkName = SOME (CL_ConstantInfo_atLps _ _)`
    (fn th => PURE_REWRITE_TAC [ONCE_REWRITE_RULE [cj 1 qi_mk_shape] th]) >>
  SIMP_TAC (srw_ss()) [] >> strip_tac >>
  qpat_x_assum `_ = cvj` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `cnP = _` SUBST_ALL_TAC >>
  SIMP_TAC (srw_ss()) [qi_comparand, cj 2 qi_mk_shape, cj 3 qi_mk_shape] >>
  qabbrev_tac `cmp = [CL_Level_subst (CL_ConstantInfo_toConstantVal CL_quotIndA).levelParams us (CL_Level_param CL_uN)]` >>
  qabbrev_tac `u = CL_Level_substFn phi (CL_ConstantInfo_toConstantVal CL_quotIndA).levelParams us CL_uN` >>
  `LENGTH cmp = 1 /\ CL_Level_substFn phi [x] cmp x = u` by
    simp [Abbr`cmp`, Abbr`u`, CL_Model_substFn_one, CL_Level_subst_def, CL_Level_eval_subst_go] >>
  `!usj. CL_Level_substFn phi [x] usj x = u ==>
      (CL_Model_FamNZ L m2 <|consts := CL_quotIndA :: env.consts; tables := env.tables|> phi
           (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_atLps CL_quotMkA [x])) usj ==>
        !rho xs a restR. LENGTH xs = 4 ==>
          CL_Model_TeleFitPA L rho (CL_Model_quotIndTy u) (xs ++ [a]) restR ==>
          CL_Semantics_interp L rho a <> CL_SetTheory_pt L) /\
      (!rho xs a restR. LENGTH xs = 4 ==>
          CL_Model_TeleFitPA L rho (CL_Model_quotIndTy u) (xs ++ [a]) restR ==>
          CL_Semantics_interp L rho a = CL_SetTheory_pt L ==>
          !ys. CL_Semantics_interp L rho (CL_Term_Term_mkAppN (m2 CL_quotMkName (CL_Level_substFn phi [x] usj)) ys) = CL_SetTheory_pt L)` by
    (rpt gen_tac >> disch_tac >>
     qspecl_then [`q`, `x`, `m2`, `<|consts := CL_quotIndA :: env.consts; tables := env.tables|>`] mp_tac
       (UNDISCH (Q.SPEC `L` CL_Model_quotRuleExtra_of)) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`m2 CL_quotMkName (CL_Level_substFn phi [x] usj)`, `u`, `usj`, `phi`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- simp [] >>
     disch_then (qspec_then `\rho a. ?xs restR. LENGTH xs = 4 /\ CL_Model_TeleFitPA L rho (CL_Model_quotIndTy u) (xs ++ [a]) restR` mp_tac) >>
     simp [] >> impl_tac >- metis_tac [qi_peel] >> metis_tac []) >>
  conj_tac >- metis_tac [] >>
  conj_tac >-
    (rpt strip_tac >>
     `u <> 0` by metis_tac [CL_Model_quotMk_neverProp_ne_zero] >>
     `TVja = CL_Model_quotMkTy (CL_Level_substFn phi [x] usj x)` by metis_tac [SOME_11] >>
     qpat_x_assum `TVja = _` SUBST_ALL_TAC >>
     drule_then (qx_choose_then `y1` (qx_choose_then `y2` (qx_choose_then `y3` SUBST_ALL_TAC))) qi_len3 >>
     `?x1 x2. MEM x1 xs /\ MEM x2 xs /\
        L.Mem (CL_Semantics_interp L rho x1) (CL_SetTheory_univ L u) /\
        L.Mem (CL_Semantics_interp L rho x2) (CL_SetModel_relSpace L (CL_Semantics_interp L rho x1)) /\
        L.Mem (CL_Semantics_interp L rho (CL_Term_Term_mkAppN (m2 CL_quotMkName (CL_Level_substFn phi [x] usj)) [y1;y2;y3]))
          (CL_SetTheory_quotSet L u (CL_Semantics_interp L rho x1) (CL_Semantics_interp L rho x2))` by metis_tac [qi_peel] >>
     `?restC'. CL_Model_TeleFitPA L rho (CL_Model_quotMkTy u) [x1;x2;y3] restC' /\
        CL_Semantics_interp L rho
          (CL_Term_Term_mkAppN (m2 CL_quotMkName (CL_Level_substFn phi [x] cmp)) [x1;x2;y3]) =
        CL_Semantics_interp L rho
          (CL_Term_Term_mkAppN (m2 CL_quotMkName (CL_Level_substFn phi [x] usj)) [y1;y2;y3])` by
       (irule CL_Model_quotRuleT_of >> simp [] >> metis_tac []) >>
     qexistsl_tac [`cmp`, `[x1;x2;y3]`, `CL_Model_quotMkTy u`, `restC'`] >>
     simp [DROP_def] >> metis_tac [MEM]) >>
  rpt gen_tac >> disch_tac >> disch_tac >> gen_tac >> disch_tac >>
  conj_tac >-
    (`CL_Level_substFn phi [x] usj x = u` by metis_tac [FUN_EQ_THM] >> metis_tac []) >>
  rw [CL_Model_IotaIndexPin_def] >>
  qexistsl_tac [`restC`, `[]`] >> simp [CL_Term_Term_mkAppN_def]
QED
