Theory CL3_Model_DivModCert_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_EvalLemmas CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Level CLT_Kernel_CoreDefs CL_Verify_EnvWF_1 CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax
  CL_Semantics_Kit_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CL_Semantics_Interp_1 CLT_Semantics_WellDenoted CL_Verify_EnvGuards_1 CLT_Kernel_ExprOps CL_Verify_Denote_1
  CLT_Term_Subst CLT_Verify_Denote_VClosed CLT_SetTheory_Core CLT_Model_Env_EnvModel CL_Model_Env_EnvModel_1
  CL_Kernel_Expr_2 CLT3_Kernel_CoreDefs CL_Verify_Denote_Shift_3 CL_Kernel_Name_1 CL_Verify_Denote_Closed_1
  CLT_Verify_Denote CL3_Verify_EnvGuards_1 CL3_Semantics_DivModEval_1 CL3_Kernel_Checker_1
  CL3_Kernel_CoreDefs_1 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Verify_DivModInv_1
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5
  CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10
  CL3_Model_NatEqs_11 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_Denote_Pinned_1
  CL3_Model_DivModCert_1 CL3_Model_DivModCert_2 CL3_Model_DivModCert_3 CL3_Model_DivModCert_4
  CL3_Model_DivModCert_5 CL3_Model_DivModCert_6 CL3_Model_DivModCert_7 CL3_Model_DivModCert_8
  CL3_Model_DivModCert_9 CL3_Model_DivModCert_10 CL3_Model_DivModCert_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem dmFrame_dependency_names:
  MEM c CL_natDivModNames ==>
  MEM CL_natBleName (CL_natOpDeps c) /\ MEM c (CL_natOpDeps c) /\
  ~MEM CL_natBeqName (CL_natOpDeps c)
Proof
  simp [CL_natDivModNames_def, MEM] >> strip_tac >> gvs [] >>
  simp [CL_natOpDeps_def, CL_Str_11,
    CL_natPredName_def, CL_natAddName_def, CL_natSubName_def,
    CL_natMulName_def, CL_natPowName_def, CL_natBeqName_def,
    CL_natBleName_def, CL_natDivName_def, CL_natModName_def,
    CL_natGcdName_def, CL_natLandName_def, CL_natLorName_def,
    CL_natXorName_def, CL_natShiftLeftName_def, CL_natShiftRightName_def]
QED

Theorem dmFrame_find_down:
  n <> c ==>
  CL_Env_findQ
    <|consts := CL_ConstantInfo_defnInfo
                  (<|name := c; levelParams := lps; type := ty|> : CL_ConstantVal)
                  v h :: env.consts; tables := env.tables|> n = CL_Env_findQ env n
Proof
  rw [CL_Env_findQ_def, FIND_thm, CL_ConstantInfo_name_def,
      CL_ConstantInfo_toConstantVal_def] >> metis_tac []
QED

Theorem dmFrame_find_self:
  CL_Env_findQ
    <|consts := CL_ConstantInfo_defnInfo
                  (<|name := c; levelParams := lps; type := ty|> : CL_ConstantVal)
                  v h :: env.consts; tables := env.tables|> c =
  SOME (CL_ConstantInfo_defnInfo
          (<|name := c; levelParams := lps; type := ty|> : CL_ConstantVal) v h)
Proof
  simp [CL_Env_findQ_cons, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]
QED

Theorem dmFrame_mem_type:
  CL_Model_EnvModelM L env m ds /\ CL_Env_findQ env n = SOME ci /\
  CL_Verify_denote m env psi 0 (CL_ConstantInfo_toConstantVal ci).type = SOME ta ==>
  L.Mem (CL_Semantics_interp L rho (m n psi)) (CL_Semantics_interp L rho ta)
Proof
  rw [CL_Model_EnvModelM_def] >>
  `MEM ci env.consts /\ CL_ConstantInfo_name ci = n`
    by metis_tac [CL_Env_findQ_mem, CL_Env_findQ_name] >>
  metis_tac []
QED

Theorem dmFrame_universe:
  CL_SetTheory L /\ CL_Model_EnvModelM L env m ds /\ CL_Env_findQ env n = SOME ci /\
  (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_sort (CL_Level_succ CL_Level_zero) ==>
  L.Mem (CL_Semantics_interp L rho (m n psi)) (CL_SetTheory_univ L 1)
Proof
  strip_tac >>
  `CL_Verify_denote m env psi 0 (CL_ConstantInfo_toConstantVal ci).type =
   SOME (CL_Term_Term_sort 1)` by simp [CL_Verify_denote_sort, CL_Level_eval_def] >>
  metis_tac [dmFrame_mem_type, CL_Semantics_interp_sort]
QED

Theorem dmFrame_ctor_member:
  CL_Model_EnvModelM L env m ds /\ CL_Env_findQ env n = SOME ci /\
  CL_Env_findQ env t = SOME ti /\ (CL_ConstantInfo_toConstantVal ti).levelParams = [] /\
  (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_const t [] ==>
  L.Mem (CL_Semantics_interp L rho (m n psi)) (CL_Semantics_interp L rho (m t psi))
Proof
  strip_tac >> irule dmFrame_mem_type >> simp [] >>
  metis_tac [CL_Model_denote_levelless_const]
QED

Theorem dmFrame_binary_type:
  n <> CL_natBeqName /\ n <> CL_natBleName /\ n <> CL_natPredName /\
  CL_natOpTyPinned env n ty ==>
  ty = CL_Expr_forallE (CL_Expr_const CL_natName [])
         (CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_const CL_natName []))
Proof
  strip_tac >>
  drule_all_then strip_assume_tac CL_Semantics_natOpTyPinned_binaryE >>
  gvs [CL_natOpCod_def]
QED

(* Lean: ConLeche.Model.dmFrame_of  Model_DivModCert.lean:1656 *)
Theorem CL_Model_dmFrame_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c:CL_Name) (lps:CL_Name list) (type':CL_Expr) (value':CL_Expr) (hint:CL_ReducibilityHint).
          MEM c CL_natDivModNames ==>
          CL_divModEnvGuard
            <| consts := (CL_ConstantInfo_defnInfo
                          (<| name := c ; levelParams := lps ; type := type' |> : CL_ConstantVal)
                          value'
                          hint ::
                          env.consts) ;
               tables := env.tables |>
            c ==>
          EVERY
            (CL_natOpPinnedOk
               <| consts := (CL_ConstantInfo_defnInfo
                             (<| name := c ; levelParams := lps ; type := type' |> : CL_ConstantVal)
                             value'
                             hint ::
                             env.consts) ;
                  tables := env.tables |>)
            (CL_natOpDeps c) ==>
          (!(A:(CL_Name -> num) -> CL_Term_Term) (Ta:(CL_Name -> num) -> CL_Term_Term).
             (!(psi:CL_Name -> num). CL_Verify_denote (FST mp) env psi 0 value' = SOME (A psi)) ==>
             (!(psi:CL_Name -> num) (k:num). CL_Term_Term_liftN 1 (A psi) k = A psi) ==>
             ~CL_Expr_hasFvar value' ==>
             CL_Expr_looseBVarsBounded 0 value' ==>
             (!(psi:CL_Name -> num). CL_Verify_denote (FST mp) env psi 0 type' = SOME (Ta psi)) ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (Ta psi)) ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (A psi)) ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V).
                L.Mem (CL_Semantics_interp L rho (A psi)) (CL_Semantics_interp L rho (Ta psi))) ==>
             (!(psi:CL_Name -> num). CL_Model_DmFrame L env (FST mp) c A value' psi))))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> rpt disch_tac >> rpt gen_tac >> rpt disch_tac >> gen_tac >>
  qabbrev_tac `env2 = <|consts := CL_ConstantInfo_defnInfo
       (<|name := c; levelParams := lps; type := type'|> : CL_ConstantVal)
       value' hint :: env.consts; tables := env.tables|>` >>
  drule_then strip_assume_tac CL_divModEnvGuard_inv >>
  drule_then strip_assume_tac CL_natOpGuard_inv >>
  drule_then strip_assume_tac CL_natDivModNames_ne_env >>
  drule_then strip_assume_tac dmFrame_dependency_names >>
  `!n. n <> c ==> CL_Env_findQ env2 n = CL_Env_findQ env n`
    by (qunabbrev_tac `env2` >> simp [dmFrame_find_down]) >>
  `!n. MEM n (CL_natOpDeps c) ==> CL_natOpPinnedOk env2 n`
    by fs [EVERY_MEM] >>
  `!n. MEM n (CL_natOpDeps c) /\ n <> c ==>
       ?ci. CL_Env_findQ env n = SOME ci /\ (CL_ConstantInfo_toConstantVal ci).levelParams = [] /\
            CL_natOpTyPinned env2 n (CL_ConstantInfo_toConstantVal ci).type`
    by (rpt strip_tac >>
        `CL_natOpPinnedOk env2 n` by metis_tac [] >>
        drule_then strip_assume_tac CL_natOpPinnedOk_inv >>
        `CL_Env_findQ env2 n = CL_Env_findQ env n`
          by (first_x_assum (drule_then ACCEPT_TAC)) >>
        fs []) >>
  `?ciN ciZ ciS.
    CL_Env_findQ env CL_natName = SOME ciN /\
    CL_Env_findQ env CL_natZeroName = SOME ciZ /\
    CL_Env_findQ env CL_natSuccName = SOME ciS /\
    (CL_ConstantInfo_toConstantVal ciN).levelParams = [] /\
    (CL_ConstantInfo_toConstantVal ciZ).levelParams = [] /\
    (CL_ConstantInfo_toConstantVal ciS).levelParams = [] /\
    (CL_ConstantInfo_toConstantVal ciN).type = CL_Expr_sort (CL_Level_succ CL_Level_zero) /\
    (CL_ConstantInfo_toConstantVal ciZ).type = CL_Expr_const CL_natName [] /\
    (CL_ConstantInfo_toConstantVal ciS).type =
         CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_const CL_natName [])`
    by (drule_then strip_assume_tac CL_natLitSupported_inv >>
        qexistsl_tac [`CL_ConstantInfo_indInfo cv caps`,
                      `CL_ConstantInfo_ctorInfo cv0 i0 j0 T0`,
                      `CL_ConstantInfo_ctorInfo cv1 i1 j1 T1`] >>
        simp [CL_ConstantInfo_toConstantVal_def] >> metis_tac []) >>
  `?ci. CL_Env_findQ env CL_natBleName = SOME ci /\
        (CL_ConstantInfo_toConstantVal ci).levelParams = [] /\
        CL_natOpTyPinned env2 CL_natBleName (CL_ConstantInfo_toConstantVal ci).type`
    by metis_tac [] >>
  `CL_natBleName <> CL_natPredName` by simp [CL_natBleName_def, CL_natPredName_def, CL_Str_11] >>
  drule_all_then strip_assume_tac CL_Semantics_natOpTyPinned_binaryE >>
  drule_then strip_assume_tac CL_Semantics_natOpCod_ble >>
  `?ciT ciF. CL_Env_findQ env CL_boolTrueName = SOME ciT /\
             CL_Env_findQ env CL_boolFalseName = SOME ciF /\
             (CL_ConstantInfo_toConstantVal ciT).levelParams = [] /\
             (CL_ConstantInfo_toConstantVal ciF).levelParams = [] /\
             (CL_ConstantInfo_toConstantVal ciT).type = CL_Expr_const CL_boolName [] /\
             (CL_ConstantInfo_toConstantVal ciF).type = CL_Expr_const CL_boolName []`
    by (qpat_x_assum `(c = CL_natBeqName \/ _) ==> _`
          (mp_tac o REWRITE_RULE [ASSUME ``MEM c CL_natDivModNames``, OR_CLAUSES]) >>
        rpt strip_tac >> fs [] >> metis_tac [SOME_11]) >>
  `CL_Env_findQ env2 c = SOME (CL_ConstantInfo_defnInfo
        (<|name := c; levelParams := lps; type := type'|> : CL_ConstantVal) value' hint)`
    by (qunabbrev_tac `env2` >> simp [dmFrame_find_self]) >>
  `CL_natOpTyPinned env2 c type'`
    by (`CL_natOpPinnedOk env2 c` by metis_tac [] >>
        drule_then strip_assume_tac CL_natOpPinnedOk_inv >>
        gvs [CL_ConstantInfo_toConstantVal_def]) >>
  gvs [] >>
  `!rho. L.Mem (CL_Semantics_interp L rho (FST mp CL_natName psi)) (CL_SetTheory_univ L 1)`
    by metis_tac [dmFrame_universe] >>
  `!rho. L.Mem (CL_Semantics_interp L rho (FST mp CL_boolName psi)) (CL_SetTheory_univ L 1)`
    by metis_tac [dmFrame_universe] >>
  `CL_Verify_EqStored env`
    by (`CL_Verify_BasisPinnedTT env (FST mp)` by fs [CL_Model_EnvModel_def] >>
        drule_then irule CL_Verify_BasisPinnedTT_eqStored >> fs []) >>
  `CL_Term_Term_Closed (A psi)`
    by (`!n phi. CL_Term_Term_Closed (FST mp n phi)` by fs [CL_Model_EnvModel_def] >>
        metis_tac [REWRITE_RULE [CL_Verify_denoteClosed_def] CL_Verify_denote_closed]) >>
  `!d. CL_Verify_denote (FST mp) env psi d value' = SOME (A psi)`
    by (rpt gen_tac >> irule CL_Verify_denote_depth_of_closed >>
        simp [] >> metis_tac [CL_Model_EnvModel_acval_closed]) >>
  `CL_natName <> c /\ CL_boolName <> c` by metis_tac [] >>
  simp [CL_Model_DmFrame_def] >> rpt conj_tac
  >- (simp [CL_Model_dmHeadNames_def, CL_Model_dmBinNames_def,
             CL_Model_dmUnNames_def, MEM_APPEND, MEM_FILTER] >> metis_tac [])
  >- (simp [CL_Model_dmLeaf_def, CL_Verify_acvalWith_def] >>
      rw [] >> fs [CL_Model_EnvModel_def])
  >- (simp [CL_Model_dmLeaf_def, CL_Verify_acvalWith_def] >> rw [] >>
      irule CL_Semantics_interp_closed >>
      fs [CL_Model_EnvModel_def, CL_Term_Term_Closed_def])
  >- (simp [CL_Model_dmBinNames_def, MEM_FILTER] >> rpt strip_tac >>
      `n <> CL_natBeqName` by metis_tac [] >>
      Cases_on `n = c`
      >- (gvs [CL_Model_dmLeaf_def, CL_Verify_acvalWith_def] >>
          `type' = CL_Expr_forallE (CL_Expr_const CL_natName [])
            (CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_const CL_natName []))`
            by metis_tac [dmFrame_binary_type] >>
          `Ta psi = CL_Term_Term_pi (FST mp CL_natName psi)
              (CL_Term_Term_pi (FST mp CL_natName psi) (FST mp CL_natName psi))`
            by metis_tac [CL_Model_denote_pinnedBinTy, SOME_11] >>
          drule_then (fn th => irule (Q.SPECL [`env`, `FST mp`] th)) CL_Model_dmBinV_of_parts >>
          fs [] >> metis_tac []) >>
      simp [CL_Model_dmLeaf_def, CL_Verify_acvalWith_def] >>
      drule_then (fn th => irule (Q.SPECL [`env`, `mp`] th)) CL_Model_dmBinV_of_stored >> simp [] >>
      metis_tac [dmFrame_binary_type])
  >- (simp [CL_Model_dmUnNames_def] >> rpt strip_tac >>
      gvs [CL_Model_dmLeaf_def, CL_Verify_acvalWith_def] >>
      drule_then (fn th => irule (Q.SPECL [`env`, `mp`] th)) CL_Model_dmUnV_of_stored >>
      simp [] >> metis_tac [])
  >- (simp [CL_Model_dmLeaf_def, CL_Verify_acvalWith_def] >>
      drule_then (fn th => irule (Q.SPECL [`env`, `mp`] th)) CL_Model_dmBinV_of_stored >>
      simp [] >> metis_tac [])
  >- (simp [CL_Model_dmLeaf_def, CL_Verify_acvalWith_def] >>
      metis_tac [dmFrame_ctor_member])
  >- (rpt strip_tac >> gvs [CL_Model_dmLeaf_def, CL_Verify_acvalWith_def] >>
      irule dmFrame_ctor_member >> simp [] >> metis_tac [])
QED
