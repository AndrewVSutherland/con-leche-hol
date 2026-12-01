Theory CL3_Model_BasisBlocks_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude CLT_Kernel_Env
  CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Verify_Denote_OpenVars CLT_Kernel_Expr CLT_SetTheory_Derive_Pt
  CLT_Verify_EnvPreds CLT_SetTheory_Derive_Omega CLT_Kernel_Name CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CLT_Model_Env_Laws CLT_Term_Const CLT_Verify_Denote_Pinned
  CLT_Semantics_WellDenoted CLT_Kernel_CoreDefs CLT_Kernel_Basis_Nat CL_SetModel_Ops_3 CLT_SetTheory_Basic
  CLT_Kernel_Level CLT_SetModel_Ops CLT_SetTheory_Core CLT_SetTheory_Derive_Natrec CLT_Model_Env_EnvModel
  CLT_SetModel_Value CLT_Verify_Level CLT_Verify_Denote CL3_SetModel_Value_1 CL3_SetModel_Value_2
  CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_Model_Levels_1 CL3_Model_Levels_2 CL3_Model_Env_EnvModel_1
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_SetTheory_Basic_1 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Semantics_BasisRules_1 CL3_Model_BasisBlocks_1
  CL3_Model_BasisBlocks_2 CL3_Model_BasisBlocks_3 CL3_Model_BasisBlocks_4 CL3_Model_BasisBlocks_5
  CL3_Model_BasisBlocks_6 CL3_Model_BasisBlocks_7 CL3_Model_BasisBlocks_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.natRecZeroLaw  Model_BasisBlocks.lean:1240 *)
Theorem CL_Model_natRecZeroLaw:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> m2 ==>
          CL_Env_findQ env CL_natName = SOME CL_natI ==>
          CL_Env_findQ env CL_natZeroName = SOME CL_natZeroA ==>
          CL_Env_findQ env CL_natSuccName = SOME CL_natSuccA ==>
          m2 =
            CL_Verify_acvalWith m (CL_ConstantInfo_name CL_natRecA)
              (\(psi:CL_Name -> num). CL_Term_Term_const CL_Term_BConst_natRec [psi CL_uN]) ==>
          (!(phi:CL_Name -> num).
             CL_Model_RecRuleLaw L <| consts := (CL_natRecA :: env.consts) ; tables := env.tables |> m2 phi
               (CL_ConstantInfo_name CL_natRecA)
               (CL_ConstantInfo_toConstantVal CL_natRecA)
               3
               3
               F
               CL_Semantics_natRecZeroRule)))
Proof
  rpt strip_tac >>
  PURE_REWRITE_TAC [CL_Model_RecRuleLaw_def] >> rpt conj_tac
  >- simp []
  >>~ [‘CL_Model_RecRuleExtra _ _ _ _ _ _ _ _ _’] >-
    (irule CL_Model_natRecZeroExtra >> metis_tac [])
  >>~ [‘CL_Model_RecRuleFit _ _ _ _ _ _ _ _’] >-
    (irule CL_Model_natRecZeroFit >> metis_tac []) >>
  rpt gen_tac >> disch_tac >>
  qabbrev_tac ‘EE = <| consts := CL_natRecA :: env.consts; tables := env.tables |>’ >>
  qabbrev_tac ‘cv = CL_ConstantInfo_toConstantVal CL_natRecA’ >>
  qabbrev_tac ‘psi = CL_Level_substFn phi cv.levelParams us’ >>
  qexists_tac ‘CL_Model_natZeroRa psi’ >> rpt conj_tac
  >- (‘CL_Model_AcvalParamsAt EE m2’ by
        fs [Abbr ‘EE’, CL_Model_AcvalParamsAt_def, CL_Model_EnvModel_def] >>
      simp [CL_Model_denote_instLevels, Abbr ‘psi’] >>
      qpat_x_assum ‘m2 = _’ SUBST1_TAC >> unabbrev_all_tac >>
      irule CL_Model_denote_natRec_zeroRhs >> metis_tac [])
  >- metis_tac [CL_Model_natZeroRa_wellDenoted]
  >- simp [CL_Semantics_natRecZeroRule_def] >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >> rpt (disch_then assume_tac) >>
  ‘CL_natZeroName <> CL_ConstantInfo_name CL_natRecA’ by EVAL_TAC >>
  ‘CL_Env_findQ EE CL_natZeroName = SOME CL_natZeroA’ by
    (‘<|consts := env.consts; tables := env.tables|> = env’ by
       simp [CL_Env_component_equality] >>
     simp [Abbr ‘EE’, CL_Env_findQ_cons]) >>
  ‘cnP = 0’ by fs [CL_Semantics_natRecZeroRule_def, CL_natZeroA_def] >>
  ‘ys = []’ by fs [CL_Semantics_natRecZeroRule_def, LENGTH_NIL] >>
  ‘CL_Verify_denote m2 EE phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) =
    SOME (CL_Term_Term_pi (CL_Model_natMotiveTy psi)
      (CL_Term_Term_pi
        (CL_Term_Term_app (CL_Term_Term_bvar 0) (CL_Term_Term_const CL_Term_BConst_natZero []))
        (CL_Term_Term_pi CL_Model_natStepTy
          (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_nat [])
            (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 0))))))’ by
    (unabbrev_all_tac >> irule CL_Model_natRecTyRead >> simp [] >>
     qexistsl_tac [‘\theta. CL_Term_Term_const CL_Term_BConst_natRec [theta CL_uN]’, ‘L’, ‘m’] >>
     qpat_x_assum ‘m2 = _’ SUBST_ALL_TAC >> simp []) >>
  qpat_x_assum ‘CL_Verify_denote m2 EE phi 0 _ = SOME (CL_Term_Term_pi _ _)’ (fn h =>
    qpat_x_assum ‘CL_Verify_denote m2 EE phi 0 _ = SOME TVa’ (fn h2 =>
      SUBST_ALL_TAC (REWRITE_RULE [optionTheory.SOME_11] (TRANS (SYM h2) h)))) >>
  qpat_x_assum ‘ys = []’ SUBST_ALL_TAC >>
  RULE_ASSUM_TAC (REWRITE_RULE [CL_Term_Term_mkAppN_def]) >>
  qpat_assum ‘CL_SetTheory L’ (fn h =>
    qspecl_then [‘psi’, ‘rho’, ‘xs’] mp_tac (MP (Q.SPEC ‘L’ CL_Model_natRecTelescope) h)) >>
  qpat_assum ‘LENGTH xs = 3’ (fn h => simp_tac bool_ss [h]) >>
  disch_then drule >> disch_then strip_assume_tac >>
  ‘!theta. m2 CL_natZeroName theta = CL_Term_Term_const CL_Term_BConst_natZero []’ by
    (gen_tac >> qpat_x_assum ‘m2 = _’ SUBST1_TAC >>
     simp [CL_Verify_acvalWith_ne] >>
     drule_then (qspecl_then [‘env’, ‘m’] mp_tac) CL_Model_EnvModel_acval_pinned >>
     simp [] >> disch_then (qspecl_then [‘CL_natZeroName’, ‘CL_natZeroA’] mp_tac) >>
     simp [CL_reservedBasisNames_def] >> disch_then irule >> EVAL_TAC) >>
  ‘m2 (CL_ConstantInfo_name CL_natRecA) psi =
     CL_Term_Term_const CL_Term_BConst_natRec [psi CL_uN]’ by
    simp [CL_Verify_acvalWith_self] >>
  qpat_x_assum ‘m2 = _’ kall_tac >>
  simp [CL_Semantics_natRecZeroRule_def, CL_Term_Term_mkAppN_def] >>
  conj_tac
  >- simp [CL_Semantics_interp_def, CL_SetModel_bval_def,
       CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, listTheory.oEL_def,
       CL_Model_natZeroRa_interp, CL_SetModel_natRecV_app, CL_SetTheory_natrec_zero,
       CL_SetTheory_natzero_mem, CL_SetModel_app_lamV] >>
  strip_tac >> irule CL_Model_natZeroRa_transport >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qpat_assum ‘!a. _ ==> CL_Semantics_WellDenoted L rho a’ irule >>
  simp_tac bool_ss []
QED
