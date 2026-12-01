Theory CL3_Model_DivModCert_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Currency
  CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_WellDenoted CLT_SetModel_Ops
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_TypeU
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Level CLT_Verify_Shift CLT3_Kernel_Checker
  CLT3_Kernel_Env CLT3_Kernel_NatOpPinSet CLT_SetTheory_Derive_Univ CLT_Verify_InferLeaves CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Semantics_Interp_1 CL_Verify_Denote_1
  CL3_Semantics_DivModEval_1 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Verify_Denote_Pinned_1
  CL3_Kernel_Checker_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_TypeChecker_1 CL3_Model_Claims_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Env_Laws_1 CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Verify_DivModInv_1
  CL3_Verify_EnvGuards_1 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4
  CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9
  CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Model_DivModCert_1 CL3_Model_DivModCert_2 CL3_Model_DivModCert_3
  CL3_Model_DivModCert_4 CL3_Model_DivModCert_5 CL3_Model_DivModCert_6 CL3_Model_DivModCert_7
  CL3_Model_DivModCert_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem guard_subst_app[local]:
  !c v f a. CL_Expr_substConst0 c v (CL_Expr_app f a) =
    CL_Expr_app (CL_Expr_substConst0 c v f) (CL_Expr_substConst0 c v a)
Proof
  simp [CL_Expr_substConst0_def]
QED

(* Lean: ConLeche.Model.dmGuardSpine  Model_DivModCert.lean:1031 *)
Theorem CL_Model_dmGuardSpine:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c:CL_Name) (A:(CL_Name -> num) -> CL_Term_Term) (value':CL_Expr) (psi:CL_Name -> num).
          CL_Model_DmFrame L env (FST mp) c A value' psi ==>
          CL_Model_EqLaw L env (FST mp) ==>
          (!(t1:CL_Expr) (t2:CL_Expr) (bn:CL_Name).
             bn = CL_boolTrueName \/ bn = CL_boolFalseName ==>
             CL_Model_dmNatFrag (CL_Model_dmBinNames c) (CL_Model_dmUnNames c) t1 ==>
             CL_Model_dmNatFrag (CL_Model_dmBinNames c) (CL_Model_dmUnNames c) t2 ==>
             (!(rho0:num -> 'V) (d:num).
                ?(ga:CL_Term_Term).
                  CL_Verify_denote (FST mp) env psi d
                    (CL_Expr_substConst0 c value'
                       (CL_Expr_app
                          (CL_Expr_app
                             (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero])
                                (CL_Expr_const CL_boolName []))
                             (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBleName []) t1) t2))
                          (CL_Expr_const bn []))) =
                    SOME ga /\
                  (!(rho:num -> 'V).
                     L.Mem (rho (d - 1 - 0)) (CL_Semantics_interp L rho0 (FST mp CL_natName psi)) ==>
                     L.Mem (rho (d - 1 - 1)) (CL_Semantics_interp L rho0 (FST mp CL_natName psi)) ==>
                     CL_Semantics_WellDenoted L rho ga /\
                     CL_Semantics_interp L rho ga =
                       CL_SetTheory_eqv L
                         (CL_SetTheory_app L
                            (CL_SetTheory_app L
                               (CL_Semantics_interp L rho
                                  (CL_Model_dmLeaf L env (FST mp) c A psi CL_natBleName))
                               (CL_Semantics_dmEvalV L
                                  (\(n:CL_Name).
                                     CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi n))
                                  (rho (d - 1 - 0))
                                  (rho (d - 1 - 1))
                                  t1))
                            (CL_Semantics_dmEvalV L
                               (\(n:CL_Name).
                                  CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi n))
                               (rho (d - 1 - 0))
                               (rho (d - 1 - 1))
                               t2))
                         (CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi bn)))))))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >> PairCases_on `mp` >>
  RULE_ASSUM_TAC (REWRITE_RULE [pairTheory.FST,pairTheory.SND]) >>
  REWRITE_TAC [pairTheory.FST,pairTheory.SND] >>
  rpt gen_tac >> disch_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >> disch_tac >> disch_tac >> rpt gen_tac >>
  (* Grade both input expressions against the Nat carrier at rho0. *)
  mp_tac (Q.SPEC `rho0` (UNDISCH (Q.SPECL [`c`,`A`,`value'`,`psi`]
    (UNDISCH (REWRITE_RULE [pairTheory.FST,pairTheory.SND] (Q.SPECL [`env`,`(mp0,mp1 : 'V CL_Model_LfpDatum list)`] (UNDISCH (Q.SPEC `L` CL_Model_dmWalkInputs)))))))) >>
  disch_then strip_assume_tac >>
  mp_tac (UNDISCH (Q.SPECL [`c`,`A`,`value'`,`psi`]
    (UNDISCH (REWRITE_RULE [pairTheory.FST,pairTheory.SND] (Q.SPECL [`env`,`(mp0,mp1 : 'V CL_Model_LfpDatum list)`] (UNDISCH (Q.SPEC `L` CL_Model_DmFrame_read))))))) >>
  disch_tac >>
  mp_tac (UNDISCH (Q.SPECL [`c`,`A`,`value'`,`psi`]
    (UNDISCH (REWRITE_RULE [pairTheory.FST,pairTheory.SND] (Q.SPECL [`env`,`(mp0,mp1 : 'V CL_Model_LfpDatum list)`] (UNDISCH (Q.SPEC `L` CL_Model_DmFrame_boolLeaf))))))) >>
  disch_tac >>
  qpat_x_assum `CL_Model_EnvModel _ _ _ /\ CL_Model_EnvModelM _ _ _ _`
    strip_assume_tac >>
  qpat_x_assum `CL_Model_DmFrame _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_DmFrame_def]) >>
  `!n rho. CL_Semantics_WellDenoted L rho (CL_Verify_acvalWith mp0 c A n psi)` by
    fs [CL_Model_dmLeaf_def] >>
  mp_tac (Q.SPECL [`psi`,`c`,`A`,`value'`,`CL_Model_dmBinNames c`,`CL_Model_dmUnNames c`,`d`,
      `CL_Semantics_interp L rho0 (mp0 CL_natName (psi:CL_Name -> num))`]
    (UNDISCH (Q.SPECL [`env`,`mp0`] (UNDISCH (Q.SPEC `L` CL_Model_dmNatFrag_graded))))) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (fn th => mp_tac (Q.SPEC `t1` th) >> mp_tac (Q.SPEC `t2` th)) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  (* Read the guard as a three-argument equality spine. *)
  `MEM CL_natBleName (CL_Model_dmHeadNames c) /\
   MEM bn (CL_Model_dmHeadNames c) /\ MEM CL_boolName (CL_Model_dmHeadNames c)` by
    (simp [CL_Model_dmHeadNames_def] >> metis_tac []) >>
  qpat_x_assum `!n. MEM n (CL_Model_dmHeadNames c) ==> !d. _`
    (fn th => MAP_EVERY (fn n => mp_tac (Q.SPEC n th))
      [`CL_natBleName`,`bn`,`CL_boolName`]) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (assume_tac o Q.SPEC `d`) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (assume_tac o Q.SPEC `d`) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (assume_tac o Q.SPEC `d`) >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_substConst0 _ _ t1) = SOME _`
    (fn th => assume_tac th >> qabbrev_tac `ta = ^(rand (rhs (concl th)))`) >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_substConst0 _ _ t2) = SOME _`
    (fn th => assume_tac th >> qabbrev_tac `tb = ^(rand (rhs (concl th)))`) >>
  qabbrev_tac `ble = CL_Model_dmLeaf L env mp0 c A psi CL_natBleName` >>
  qabbrev_tac `bt = CL_Model_dmLeaf L env mp0 c A psi bn` >>
  qabbrev_tac `ba = CL_Term_Term_app (CL_Term_Term_app ble ta) tb` >>
  `CL_Verify_denote mp0 env psi d
      (CL_Expr_substConst0 c value' (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBleName []) t1) t2)) = SOME ba` by
    (qunabbrev_tac `ba` >> asm_simp_tac std_ss [guard_subst_app, CL_Verify_denote_app, optionTheory.option_case_def]) >>
  qabbrev_tac `psie = CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_succ CL_Level_zero]` >>
  qexists_tac `CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app (mp0 CL_eqName psie)
    (mp0 CL_boolName psi)) ba) bt` >>
  conj_tac >-
    (qunabbrev_tac `psie` >>
     mp_tac (Q.SPECL [`CL_Expr_const CL_boolName []`,
         `CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBleName []) t1) t2`,
         `CL_Expr_const bn []`, `mp0 CL_boolName (psi:CL_Name -> num)`, `ba`, `bt`, `d`]
       (UNDISCH (Q.SPECL [`env`,`mp0`,`psi`,`c`,`value'`] CL_Model_denote_eqSpine))) >>
     asm_simp_tac std_ss []) >>
  (* Transfer the comparison to rho, then apply the equality law. *)
  gen_tac >> disch_tac >> disch_tac >>
  `CL_Semantics_interp L rho (mp0 CL_natName psi) =
   CL_Semantics_interp L rho0 (mp0 CL_natName psi)` by
    (ACCEPT_TAC (Q.SPECL [`CL_natName`,`psi`,`rho`,`rho0`]
      (UNDISCH (Q.SPECL [`env`,`mp0`] (UNDISCH (Q.SPEC `L` CL_Model_acval_interp_closed)))))) >>
  qpat_x_assum `CL_Semantics_interp L rho (mp0 CL_natName psi) = _` (fn eq =>
    qpat_x_assum `!rho. CL_Model_DmBinV L _ _ (CL_Semantics_interp L rho ble)`
      (assume_tac o REWRITE_RULE [eq] o Q.SPEC `rho`)) >>
  qpat_x_assum `!rho. _ ==> _ ==> CL_Semantics_WellDenoted L rho ta /\ _`
    (mp_tac o Q.SPEC `rho`) >>
  impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qpat_x_assum `!rho. _ ==> _ ==> CL_Semantics_WellDenoted L rho tb /\ _`
    (mp_tac o Q.SPEC `rho`) >>
  impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `CL_Semantics_WellDenoted L rho ble /\ CL_Semantics_WellDenoted L rho bt /\
   CL_Semantics_WellDenoted L rho (mp0 CL_boolName psi)` by
    (qunabbrev_tac `ble` >> qunabbrev_tac `bt` >> metis_tac []) >>
  `CL_Semantics_WellDenoted L rho ba` by
    (qunabbrev_tac `ba` >>
     mp_tac (Q.SPECL [`rho`,`ble`,`ta`,`tb`] (UNDISCH (UNDISCH (UNDISCH
       (Q.SPECL [`CL_Semantics_interp L rho0 (mp0 CL_natName (psi:CL_Name -> num))`,
          `CL_Semantics_interp L rho (mp0 CL_boolName (psi:CL_Name -> num))`,
          `CL_Semantics_interp L rho ble`,`CL_Semantics_interp L rho ta`,`CL_Semantics_interp L rho tb`]
         (UNDISCH (Q.SPEC `L` CL_Model_DmBinV_wellDenoted))))))) >>
     asm_simp_tac std_ss []) >>
  `L.Mem (CL_Semantics_interp L rho ba) (CL_Semantics_interp L rho (mp0 CL_boolName psi))` by
    (qunabbrev_tac `ba` >>
     mp_tac (Q.SPECL [`CL_Semantics_interp L rho0 (mp0 CL_natName (psi:CL_Name -> num))`,
          `CL_Semantics_interp L rho (mp0 CL_boolName (psi:CL_Name -> num))`,
          `CL_Semantics_interp L rho ble`,`CL_Semantics_interp L rho ta`,`CL_Semantics_interp L rho tb`]
         (UNDISCH (Q.SPEC `L` CL_Model_DmBinV_app))) >>
     asm_simp_tac std_ss [CL_Semantics_interp_app]) >>
  `L.Mem (CL_Semantics_interp L rho bt) (CL_Semantics_interp L rho (mp0 CL_boolName psi))` by
    (qunabbrev_tac `bt` >> metis_tac []) >>
  `L.Mem (CL_Semantics_interp L rho (mp0 CL_boolName psi))
      (CL_SetTheory_univ L (psie (CL_Verify_eqLp env)))` by
    (qunabbrev_tac `psie` >> simp [CL_Model_eqSubst_uN] >> metis_tac []) >>
  mp_tac (Q.SPEC `psie` (UNDISCH (UNDISCH (UNDISCH
    (Q.SPECL [`env`,`mp0`] (UNDISCH (Q.SPEC `L` CL_Model_EqLaw_at))))))) >>
  disch_then (fn th =>
    mp_tac (Q.SPECL [`rho`,`CL_Semantics_interp L rho (mp0 CL_boolName (psi:CL_Name -> num))`,
        `CL_Semantics_interp L rho ba`,`CL_Semantics_interp L rho bt`] (CONJUNCT1 th)) >>
    mp_tac (Q.SPECL [`rho`,`mp0 CL_boolName (psi:CL_Name -> num)`,`ba`,`bt`] (CONJUNCT2 th))) >>
  asm_simp_tac std_ss [] >> strip_tac >> disch_tac >>
  asm_simp_tac std_ss [CL_Semantics_interp_app] >>
  qunabbrev_tac `ba` >> qunabbrev_tac `ble` >> qunabbrev_tac `bt` >>
  asm_simp_tac std_ss [CL_Semantics_interp_app, CL_Model_dmLeaf_def] >>
  fs [CL_Model_dmLeaf_def]
QED
