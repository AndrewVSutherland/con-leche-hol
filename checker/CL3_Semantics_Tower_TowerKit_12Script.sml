Theory CL3_Semantics_Tower_TowerKit_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_Value CLT_SetModel_Ops CL_Semantics_Interp_1 CL_Semantics_WellDenoted_1 CLT_Term_Syntax CLT_Term_Const CLT_Prelude
  CL_SetModel_Ops_3 CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Univ_1 CLT_Semantics_WellDenoted CLT_Term_Subst
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Core CL_Semantics_Kit_1 CLT_SetModel_TupleTower
  CLT_SetTheory_Derive_TypeU CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3
  CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7
  CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_Semantics_Interp_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.mkTowerGoPos_wellDenoted  Semantics_Tower_TowerKit.lean:1067 *)
Theorem CL_Semantics_mkTowerGoPos_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(Fs:CL_Term_Term list) (rhop:num -> 'V) (bs:'V list).
          CL_Semantics_FieldsOkB L w rhop Fs ==>
          CL_Semantics_SpineFit L rhop Fs bs ==>
          CL_Semantics_WellDenoted L (CL_Semantics_consList bs rhop) (CL_Semantics_mkTowerGoPos w Fs)))
Proof
  gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  Induct_on `Fs` >> rpt gen_tac >> Cases_on `bs` >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_mkTowerGoPos_def,
        CL_Semantics_WellDenoted_def] >>
  rename1 `CL_Semantics_FieldsOkB L w rho (FF::Fs)` >>
  rename1 `L.Mem b (CL_Semantics_interp L rho FF)` >>
  strip_tac >> strip_tac >>
  `LENGTH t = LENGTH Fs` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  `CL_Semantics_shiftE (LENGTH Fs + 1) 0
     (CL_Semantics_consList t (CL_Semantics_cons b rho)) = rho` by
    (pop_assum (fn th => REWRITE_TAC [GSYM th]) >>
     simp [CL_Semantics_shiftE_consList_add, CL_Semantics_shiftE_succ_cons,
           CL_Semantics_shiftE_zero_zero] >>
     qspecl_then [`b`, `0`, `rho`] mp_tac CL_Semantics_shiftE_succ_cons >>
     simp [CL_Semantics_shiftE_zero_zero]) >>
  `CL_Semantics_consList t (CL_Semantics_cons b rho) (LENGTH Fs) = b` by
    (`CL_Semantics_consList t (CL_Semantics_cons b rho) (0 + LENGTH t) =
       CL_Semantics_cons b rho 0` by REWRITE_TAC [CL_Semantics_consList_apply_add] >>
     fs [CL_Semantics_cons_def] >> metis_tac []) >>
  fs [CL_Semantics_FieldsOkB_def] >>
  `!x. L.Mem x (CL_Semantics_interp L rho FF) ==>
       CL_Semantics_FieldsBound L w (CL_Semantics_cons x rho) Fs` by
    metis_tac [CL_Semantics_FieldsOkB_toBound] >>
  `CL_Semantics_WellDenoted L (CL_Semantics_consList t (CL_Semantics_cons b rho))
     (CL_Semantics_mkTowerGoPos w Fs)` by metis_tac [] >>
  `CL_Semantics_interp L (CL_Semantics_consList t (CL_Semantics_cons b rho))
     (CL_Semantics_mkTowerGoPos w Fs) = CL_SetTheory_Tower_mkTower L t` by
    metis_tac [CL_Semantics_mkTowerGoPos_interp] >>
  `!x. L.Mem x (CL_Semantics_interp L rho FF) ==>
       CL_Semantics_WellDenoted L (CL_Semantics_cons x rho)
         (CL_Semantics_towerBodyAV w Fs)` by metis_tac [CL_Semantics_towerBodyAV_wellDenoted] >>
  simp [CL_Semantics_consList_def, CL_Semantics_interp_def, CL_Semantics_interp_liftN,
        CL_Semantics_WellDenoted_liftN,
        GSYM (SIMP_RULE (srw_ss()) []
          (Q.SPECL [`x`, `n`, `0`, `r`] CL_Semantics_cons_shiftE)),
        CL_SetModel_bval_def, CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def] >>
  qabbrev_tac `AA = CL_Semantics_interp L rho FF` >>
  qabbrev_tac `GG = \x. CL_Semantics_interp L (CL_Semantics_cons x rho)
                              (CL_Semantics_towerBodyAV w Fs)` >>
  qabbrev_tac `BB = CL_SetModel_lamV L AA GG` >>
  `!x. L.Mem x AA ==> L.Mem (GG x) (CL_SetTheory_univ L w)` by
    (qunabbrev_tac `GG` >> rpt strip_tac >>
     simp [CL_Semantics_towerBodyAV_interp, CL_Semantics_towerSet_univ_teleOfFields]) >>
  `L.Mem BB (CL_SetModel_psigmaFibreSpace L w AA)` by
    (qunabbrev_tac `BB` >> simp [CL_SetModel_psigmaFibreSpace_def] >>
     irule CL_SetModel_lamV_mem >> simp [CL_SetTheory_IsTy_univ]) >>
  `CL_SetTheory_app L BB b =
     CL_SetTheory_Tower_towerSet L w (LENGTH Fs)
       (CL_Semantics_teleOfFields L (CL_Semantics_cons b rho) Fs)` by
    (qunabbrev_tac `BB` >> qunabbrev_tac `GG` >>
     simp [CL_SetModel_app_lamV, CL_Semantics_towerBodyAV_interp]) >>
  `CL_SetTheory_IsTy L (CL_SetTheory_app L BB b)` by
    metis_tac [CL_SetTheory_IsTy_of_mem_univ, CL_Semantics_towerSet_univ_teleOfFields] >>
  `L.Mem (CL_SetTheory_Tower_mkTower L t) (CL_SetTheory_app L BB b)` by
    simp [CL_Semantics_mkTower_mem_teleOfFields] >>
  qabbrev_tac `f0 = CL_SetModel_psigmaMkV L w w` >>
  qabbrev_tac `f1 = CL_SetTheory_app L f0 AA` >>
  qabbrev_tac `f2 = CL_SetTheory_app L f1 BB` >>
  qabbrev_tac `f3 = CL_SetTheory_app L f2 b` >>
  qabbrev_tac `P0 = \A B a. CL_SetModel_piV L (CL_SetTheory_app L B a)
                      (\x. CL_SetTheory_sigmaSet L w A (\y. CL_SetTheory_app L B y))` >>
  qabbrev_tac `P1 = \A B. CL_SetModel_piV L A (P0 A B)` >>
  qabbrev_tac `P2 = \A. CL_SetModel_piV L (CL_SetModel_psigmaFibreSpace L w A) (P1 A)` >>
  `L.Mem f0 (CL_SetModel_piV L (CL_SetTheory_univ L w) P2)` by
    (unabbrev_all_tac >> simp [CL_Semantics_psigmaMkV_ww_mem]) >>
  `L.Mem f1 (P2 AA)` by
    (qunabbrev_tac `f1` >>
     qspecl_then [`L`, `CL_SetTheory_univ L w`, `f0`, `AA`, `P2`] mp_tac
       CL_SetModel_app_mem_piV >> simp []) >>
  `L.Mem f2 (P1 AA BB)` by
    (qunabbrev_tac `f2` >>
     qspecl_then [`L`, `CL_SetModel_psigmaFibreSpace L w AA`, `f1`, `BB`, `P1 AA`] mp_tac
       CL_SetModel_app_mem_piV >> fs [Abbr `P2`]) >>
  `L.Mem f3 (P0 AA BB b)` by
    (qunabbrev_tac `f3` >>
     qspecl_then [`L`, `AA`, `f2`, `b`, `P0 AA BB`] mp_tac
       CL_SetModel_app_mem_piV >> fs [Abbr `P1`]) >>
  rpt conj_tac
  >- (qspecl_then [`L`, `CL_SetTheory_univ L w`, `f0`, `AA`, `P2`] mp_tac
        CL_SetModel_appliesTo_of_mem_piV >> simp [CL_SetTheory_IsTy_univ])
  >- (qspecl_then [`L`, `CL_SetModel_psigmaFibreSpace L w AA`, `f1`, `BB`, `P1 AA`] mp_tac
        CL_SetModel_appliesTo_of_mem_piV >> fs [Abbr `P2`] >>
      simp [CL_SetModel_psigmaFibreSpace_def, CL_SetModel_IsTy_piV])
  >- (qspecl_then [`L`, `AA`, `f2`, `b`, `P0 AA BB`] mp_tac
        CL_SetModel_appliesTo_of_mem_piV >> fs [Abbr `P1`])
  >- (qspecl_then [`L`, `CL_SetTheory_app L BB b`, `f3`, `CL_SetTheory_Tower_mkTower L t`,
        `\x. CL_SetTheory_sigmaSet L w AA (\y. CL_SetTheory_app L BB y)`] mp_tac
        CL_SetModel_appliesTo_of_mem_piV >> fs [Abbr `P0`])
QED
