Theory CL3_Model_BasisEq_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Verify_Denote_OpenVars CLT_Kernel_Basis_Names CLT_Kernel_Basis_Builder CLT_Kernel_Expr
  CLT_SetTheory_Derive_Pt CL_Semantics_Kit_1 CLT_Kernel_Basis_Eq CLT_Kernel_Name CL_SetModel_Ops_3
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Univ_1
  CL_Semantics_Interp_1 CLT_Model_Env_Laws CLT_Semantics_WellDenoted CLT_Kernel_CoreDefs CLT_Kernel_Level
  CLT_Kernel_ExprOps CLT_Term_Subst CLT_SetTheory_Core CLT_SetModel_Ops CLT_Verify_EnvPreds
  CLT_Model_Env_EnvModel CLT_Verify_Level CLT_Model_Currency CLT_Verify_Denote CL3_Model_BasisQuot_1
  CL3_Model_BasisQuot_2 CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6
  CL3_Model_BasisQuot_7 CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9 CL3_Model_BasisQuot_10
  CL3_Model_BasisQuot_11 CL3_Model_BasisQuot_12 CL3_Model_BasisQuot_13 CL3_Model_BasisQuot_14
  CL3_Model_BasisQuot_15 CL3_Model_BasisQuot_16 CL3_Model_BasisQuot_17 CL3_Model_BasisQuot_18
  CL3_Model_BasisQuot_19 CL3_Model_BasisQuot_20 CL3_Model_BasisQuot_21 CL3_Model_BasisQuot_22
  CL3_Model_BasisQuot_23 CL3_Model_BasisQuot_24 CL3_Model_BasisQuot_25 CL3_Model_BasisQuot_26
  CL3_Semantics_EqTower_1 CL3_Model_Levels_1 CL3_Model_Levels_2 CL3_Semantics_BasisRules_1
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Verify_EnvPreds_1 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_BasisEq_1 CL3_Model_BasisEq_2 CL3_Model_BasisEq_3
  CL_EvalLemmas CL3_Model_BasisEq_4 CL3_Model_BasisEq_5 CL3_Model_BasisEq_6 CL3_Model_BasisEq_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem eqRec_fit_data[local]:
  !L psi rho x1 x2 x3 x4 x5 a rest.
    CL_SetTheory L ==>
    CL_Model_TeleFitPA L rho (CL_Model_eqRecTy psi) [x1;x2;x3;x4;x5;a] rest ==>
    L.Mem (CL_Semantics_interp L rho x1) (CL_SetTheory_univ L (psi CL_uN)) /\
    L.Mem (CL_Semantics_interp L rho x2) (CL_Semantics_interp L rho x1) /\
    L.Mem (CL_Semantics_interp L rho x3)
      (CL_Model_eqRecMotiveSpace L (psi CL_u1N) (CL_Semantics_interp L rho x1)
        (CL_Semantics_interp L rho x2)) /\
    L.Mem (CL_Semantics_interp L rho x4)
      (CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho x3)
        (CL_Semantics_interp L rho x2)) (CL_SetTheory_pt L)) /\
    L.Mem (CL_Semantics_interp L rho x5) (CL_Semantics_interp L rho x1) /\
    L.Mem (CL_Semantics_interp L rho a)
      (CL_SetTheory_eqv L (CL_Semantics_interp L rho x2) (CL_Semantics_interp L rho x5))
Proof
  let
    val pi_inst = el 6 (CONJUNCTS CL_Term_Term_inst_def)
    val unzip = qpat_x_assum `CL_Model_TeleFitPA _ _ _ (_::_) _`
      (strip_assume_tac o SIMP_RULE (srw_ss())
        [CL_Model_eqRecTy_def, pi_inst, Once CL_Model_TeleFitPA_cases])
    val cons_num = CONV_RULE numLib.SUC_TO_NUMERAL_DEFN_CONV CL_Semantics_cons_def
  in
    rpt gen_tac >> strip_tac >> strip_tac >> ntac 6 unzip >>
    rfs [CL_Semantics_interp_sort, CL_Semantics_interp_inst0,
        CL_Model_interp_inst_cons1, CL_Model_interp_inst_cons2,
        CL_Model_interp_inst_cons3, CL_Model_interp_inst_cons4,
        CL_Semantics_interp_bvar, CL_Semantics_cons_def, cons_num] >>
    rfs [CL_Model_eqRecMotiveTy_data, CL_Model_eqRecMinorTy_data] >>
    qpat_x_assum `CL_SetTheory L` (fn st =>
      mp_tac (Q.SPECL [`psi`, `4`, `3`, `0`,
        `CL_Semantics_cons (CL_Semantics_interp L rho x5)
          (CL_Semantics_cons (CL_Semantics_interp L rho x4)
          (CL_Semantics_cons (CL_Semantics_interp L rho x3)
          (CL_Semantics_cons (CL_Semantics_interp L rho x2)
          (CL_Semantics_cons (CL_Semantics_interp L rho x1) rho))))`,
        `CL_Semantics_interp L rho x1`, `CL_Semantics_interp L rho x2`,
        `CL_Semantics_interp L rho x5`] (MATCH_MP CL_Model_eqSpine_interp st))) >>
    simp [CL_Semantics_cons_def, cons_num] >> strip_tac >> fs []
  end
QED

Theorem eqRec_ctor_data[local]:
  (CL_Semantics_eqRecRule).nfields = 0 /\
  (CL_Semantics_eqRecRule).ctor = CL_eqReflName /\
  CL_ConstantInfo_name CL_eqRecA <> CL_eqReflName /\
  !cvj cnP cnF iT.
    CL_eqReflA = CL_ConstantInfo_ctorInfo cvj cnP cnF iT ==>
    IS_SOME (CL_Expr_stripPis cnP cvj.type)
Proof
  simp [CL_Semantics_eqRecRule_def, CL_eqRecA_def, CL_eqReflA_def,
        CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def, CL_eqReflName_def, CL_Str_11,
        CL_BasisDSL_piI_def, CL_BasisDSL_pi_def] >>
  EVAL_TAC
QED

(* Lean: ConLeche.Model.eqRecExtra  Model_BasisEq.lean:824 *)
Theorem CL_Model_eqRecExtra:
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
             CL_Model_RecRuleExtra L <| consts := (CL_eqRecA :: env.consts) ; tables := env.tables |> m2 phi
               (CL_ConstantInfo_name CL_eqRecA)
               (CL_ConstantInfo_toConstantVal CL_eqRecA)
               5
               4
               T
               CL_Semantics_eqRecRule)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  PURE_REWRITE_TAC [CL_Model_RecRuleExtra_def] >> rpt (gen_tac ORELSE disch_tac) >>
  qabbrev_tac `env2 = <| consts := CL_eqRecA :: env.consts; tables := env.tables |>` >>
  qabbrev_tac `cv = CL_ConstantInfo_toConstantVal CL_eqRecA` >>
  qabbrev_tac `psi = CL_Level_substFn phi cv.levelParams us` >>
  `CL_Model_AcvalParamsAt env2 m2` by
    fs [CL_Model_AcvalParamsAt_def, CL_Model_EnvModel_def] >>
  `CL_Verify_denote m2 env2 phi 0
     (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) =
     SOME (CL_Model_eqRecTy psi)` by
    (qpat_x_assum `CL_Model_AcvalParamsAt env2 m2` (fn h =>
       assume_tac h >> REWRITE_TAC [MATCH_MP CL_Model_denote_instLevels h]) >>
     fs [Abbr `psi`, Abbr `env2`, Abbr `cv`] >>
     qpat_x_assum `CL_SetTheory L` (irule o MATCH_MP CL_Model_denote_eqRecA_type) >>
     simp []) >>
  `CL_Verify_denote m2 env2 phi 0
     (CL_Expr_instantiateLevelParams cv.levelParams us (CL_Semantics_eqRecRule).rhs) =
     SOME (CL_Model_eqRecRa psi)` by
    (qpat_x_assum `CL_Model_AcvalParamsAt env2 m2` (fn h =>
       assume_tac h >> REWRITE_TAC [MATCH_MP CL_Model_denote_instLevels h]) >>
     fs [Abbr `psi`, Abbr `env2`, Abbr `cv`] >>
     qpat_x_assum `CL_SetTheory L` (irule o MATCH_MP CL_Model_denote_eqRec_rhs) >>
     simp []) >>
  `m2 (CL_ConstantInfo_name CL_eqRecA) psi = CL_Semantics_eqRecValT psi` by
    simp [CL_Verify_acvalWith_self] >>
  `CL_Env_findQ env2 CL_eqReflName = SOME CL_eqReflA` by
    fs [Abbr `env2`, CL_Env_findQ_def, FIND_thm, eqRec_ctor_data] >>
  REVERSE conj_tac
  >- (rpt gen_tac >> simp [eqRec_ctor_data] >> strip_tac >>
      qpat_x_assum `CL_ConstantInfo_ctorInfo _ _ _ _ = CL_eqReflA`
        (ACCEPT_TAC o MATCH_MP (List.last (CONJUNCTS eqRec_ctor_data)) o SYM)) >>
  simp [eqRec_ctor_data] >> rpt (gen_tac ORELSE disch_tac) >>
  gvs [] >>
  `LENGTH xs = SUC (SUC (SUC (SUC (SUC 0))))` by simp [] >>
  qpat_x_assum `LENGTH xs = SUC _`
    (strip_assume_tac o SIMP_RULE bool_ss [LENGTH_EQ_NUM]) >>
  gvs [] >>
  rename1 `CL_Model_TeleFitPA L rho _ [x1;x2;x3;x4;x5;a] restR` >>
  drule_then (drule_then strip_assume_tac) eqRec_fit_data >>
  conj_tac
  >- asm_simp_tac (srw_ss()) [TAKE_def, CL_Term_Term_mkAppN_def,
       CL_Semantics_interp_app, GSYM CL_Model_eqRecRaTower_eq,
       CL_Model_eqRecRaTower_app6, CL_Model_eqRecRa_app4] >>
  fs [MEM] >>
  let
    fun step f a dom fib =
      qpat_x_assum `CL_SetTheory L` (fn h =>
        assume_tac h >> mp_tac (Q.SPECL [`rho`, f, a, dom, fib]
          (MATCH_MP CL_Model_WellDenoted_app_fibre h))) >>
      asm_simp_tac (srw_ss()) [CL_SetTheory_IsTy_univ, CL_SetModel_IsTy_piV] >>
      strip_tac
  in
    qabbrev_tac `Aset = CL_Semantics_interp L rho x1` >>
    qabbrev_tac `aa = CL_Semantics_interp L rho x2` >>
    qabbrev_tac `mm = CL_Semantics_interp L rho x3` >>
    qabbrev_tac `u = psi CL_uN` >>
    qabbrev_tac `v = psi CL_u1N` >>
    `CL_Semantics_WellDenoted L rho (CL_Model_eqRecRa psi) /\
       L.Mem (CL_Semantics_interp L rho (CL_Model_eqRecRa psi))
          (CL_Model_eqRecRaSpace L u v)` by
      simp [Abbr `u`, Abbr `v`, CL_Model_eqRecRa_data] >>
    fs [CL_Model_eqRecRaSpace_def] >>
    `CL_SetTheory_IsTy L Aset` by metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
    `L.Mem (CL_SetTheory_app L (CL_SetTheory_app L mm aa) (CL_SetTheory_pt L))
       (CL_SetTheory_univ L v)` by
      (fs [Abbr `Aset`, Abbr `aa`, Abbr `mm`, Abbr `u`, Abbr `v`] >>
       metis_tac [CL_Model_eqRecMinorTy_data]) >>
    `CL_SetTheory_IsTy L (CL_SetTheory_app L (CL_SetTheory_app L mm aa) (CL_SetTheory_pt L))`
      by metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
    `CL_SetTheory_IsTy L (CL_Model_eqRecMotiveSpace L v Aset aa)` by
      simp [CL_Model_eqRecMotiveSpace_def, CL_SetModel_IsTy_piV] >>
    step `CL_Model_eqRecRa psi` `x1` `CL_SetTheory_univ L u`
      `\A. CL_SetModel_piV L A (\a. CL_SetModel_piV L
        (CL_Model_eqRecMotiveSpace L v A a) (\M. CL_SetModel_piV L
          (CL_SetTheory_app L (CL_SetTheory_app L M a) (CL_SetTheory_pt L))
          (\z. CL_SetTheory_app L (CL_SetTheory_app L M a) (CL_SetTheory_pt L))))` >>
    step `CL_Term_Term_app (CL_Model_eqRecRa psi) x1` `x2` `Aset`
      `\a. CL_SetModel_piV L (CL_Model_eqRecMotiveSpace L v Aset a)
        (\M. CL_SetModel_piV L
          (CL_SetTheory_app L (CL_SetTheory_app L M a) (CL_SetTheory_pt L))
          (\z. CL_SetTheory_app L (CL_SetTheory_app L M a) (CL_SetTheory_pt L)))` >>
    step `CL_Term_Term_app (CL_Term_Term_app (CL_Model_eqRecRa psi) x1) x2` `x3`
      `CL_Model_eqRecMotiveSpace L v Aset aa`
      `\M. CL_SetModel_piV L
        (CL_SetTheory_app L (CL_SetTheory_app L M aa) (CL_SetTheory_pt L))
        (\z. CL_SetTheory_app L (CL_SetTheory_app L M aa) (CL_SetTheory_pt L))` >>
    step `CL_Term_Term_app (CL_Term_Term_app
      (CL_Term_Term_app (CL_Model_eqRecRa psi) x1) x2) x3` `x4`
      `CL_SetTheory_app L (CL_SetTheory_app L mm aa) (CL_SetTheory_pt L)`
      `\z. CL_SetTheory_app L (CL_SetTheory_app L mm aa) (CL_SetTheory_pt L)` >>
    asm_simp_tac (srw_ss()) [TAKE_def, CL_Term_Term_mkAppN_def]
  end
QED
