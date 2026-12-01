Theory CL3_Model_Inductives_FixKit_15
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CLT_Term_Syntax CLT_SetTheory_Derive_Pt CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CL_Semantics_Sat_1 CLT_Semantics_WellDenoted CLT_Semantics_Sat CLT_SetTheory_Core
  CLT_Model_Env_Laws CLT_Semantics_Tower_TowerKit CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2
  CL3_SetModel_TaggedSum_1 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4
  CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8
  CL3_SetModel_TupleTower_9 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2
  CL3_Model_Inductives_FixKit_3 CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6
  CL3_Model_Inductives_FixKit_7 CL3_Model_Inductives_FixKit_8 CL3_Model_Inductives_FixKit_9
  CL3_Model_Inductives_FixKit_10 CL3_Model_Inductives_FixKit_11 CL3_Model_Inductives_FixKit_12
  CL3_Model_Inductives_FixKit_13 CL3_Model_Inductives_FixKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem eta_projections_local:
  !L (fs:'V list).
    CL_SetTheory L ==>
    MAP (\j. CL_SetTheory_Tower_projS L (j + 1)
       (CL_SetTheory_Tower_inj L 0 (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L]))))
      (COUNT_LIST (LENGTH fs)) = fs
Proof
  rpt strip_tac >>
  `MAP (\j. CL_SetTheory_Tower_projS L (j + 1)
       (CL_SetTheory_Tower_inj L 0 (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L]))))
      (COUNT_LIST (LENGTH fs)) =
   MAP (\j. CL_SetTheory_Tower_projS L j (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])))
      (COUNT_LIST (LENGTH fs))` by
    (irule MAP_CONG >> fs [CL_Model_projS_succ_inj]) >>
  pop_assum SUBST1_TAC >>
  fs [GSYM CL_Semantics_projList_eq_map_range, CL_SetTheory_Tower_projList_mkTower_take]
QED

Theorem eta_parameters_local:
  !L nP nF pps ds (rho:num -> 'V) ts.
    CL_SetTheory L /\ LENGTH ds = nP + nF /\ LENGTH pps = nP /\ LENGTH ts = nP /\
    (!rho1. CL_Semantics_Sat L (REVERSE pps) rho1 <=>
       CL_Semantics_Sat L (REVERSE (TAKE nP ds)) rho1) /\
    CL_Semantics_SpineFit L rho pps ts ==>
    CL_Semantics_SpineFit L rho (TAKE nP ds) ts
Proof
  rpt strip_tac >>
  drule_then (qspecl_then [`pps`, `TAKE nP ds`] mp_tac) CL_Model_spineFit_iff_of_sat_iff >>
  fs [] >> disch_then (qspecl_then [`rho`, `ts`] mp_tac) >> fs []
QED

(* Lean: ConLeche.Model.fixEntryEtaCore  Model_Inductives_FixKit.lean:1026 *)
Theorem CL_Model_fixEntryEtaCore:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (nP:num) (nF:num) (pps:CL_Term_Term list) (ds:CL_Term_Term list) (L1:CL_Term_Term) (rho:num -> 'V).
       LENGTH ds = nP + nF ==>
       LENGTH pps = nP ==>
       (!(rho1:num -> 'V).
          CL_Semantics_Sat L (REVERSE pps) rho1 <=> CL_Semantics_Sat L (REVERSE (TAKE nP ds)) rho1) ==>
       (!(rho1:num -> 'V).
          CL_Semantics_Sat L (REVERSE (TAKE nP ds)) rho1 ==> CL_Semantics_FieldsOkB L w rho1 (DROP nP ds)) ==>
       (!(rho1:num -> 'V) (ts:'V list).
          CL_Semantics_SpineFit L rho1 pps ts ==>
          FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho1 L1) ts =
            CL_SetTheory_Tower_sumSet L w
              (CL_Semantics_sumFibre L w (CL_Semantics_consList ts rho1)
                 [DROP nP ds ++ [CL_Semantics_idxEqAV []]])) ==>
       (!(ts:'V list) (x:'V).
          LENGTH ts = nP ==>
          CL_Semantics_SpineFit L rho pps ts ==>
          L.Mem x (FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho L1) ts) ==>
          x =
            FOLDL (CL_SetTheory_app L)
              (CL_Semantics_interp L rho
                 (CL_Semantics_sumMkAV w 0 ds (DROP nP ds) (CL_Semantics_uChains [DROP nP ds])))
              (ts ++ MAP (\(j:num). CL_SetTheory_Tower_projS L (j + 1) x) (COUNT_LIST nF))))
Proof
  rpt strip_tac >>
  `L.Mem x (CL_SetTheory_Tower_sumSet L w
    (CL_Semantics_sumFibre L w (CL_Semantics_consList ts rho)
      [DROP nP ds ++ [CL_Semantics_idxEqAV []]]))` by
    (qpat_x_assum `!rho1 ts1. CL_Semantics_SpineFit _ _ _ _ ==> FOLDL _ _ _ = _`
       (qspecl_then [`rho`, `ts`] mp_tac) >>
     asm_rewrite_tac [] >> disch_then (SUBST1_TAC o SYM) >> FIRST_ASSUM ACCEPT_TAC) >>
  Cases_on `w = 0`
  >- (fs [] >>
      drule_then (qspecl_then [`CL_Semantics_consList ts rho`, `DROP nP ds`, `x`] mp_tac)
        CL_Model_fixFibre_zero_elim >>
      fs [CL_Semantics_sumMkAV_zero, CL_Semantics_foldl_app_pt']) >>
  drule_then (qspec_then `w` mp_tac) CL_Model_fixFibre_elim >>
  asm_rewrite_tac [] >>
  disch_then (qspecl_then [`CL_Semantics_consList ts rho`, `DROP nP ds`, `x`] mp_tac) >>
  asm_rewrite_tac [] >> strip_tac >>
  `LENGTH fs = nF` by
    (imp_res_tac CL_Semantics_SpineFit_length_eq >> fs []) >>
  `MAP (\j. CL_SetTheory_Tower_projS L (j + 1) x) (COUNT_LIST nF) = fs` by
    (qpat_x_assum `x = _` SUBST1_TAC >>
     qpat_x_assum `LENGTH fs = nF` (SUBST1_TAC o SYM) >>
     irule eta_projections_local >> FIRST_ASSUM ACCEPT_TAC) >>
  `CL_Semantics_SpineFit L rho (TAKE nP ds) ts` by
    (mp_tac (Q.SPECL [`L`, `nP`, `nF`, `pps`, `ds`, `rho`, `ts`] eta_parameters_local) >>
     asm_rewrite_tac []) >>
  `CL_Semantics_Sat L (REVERSE (TAKE nP ds)) (CL_Semantics_consList ts rho)` by
    (drule_then (qspecl_then [`TAKE nP ds`, `ts`, `[]`, `rho`] mp_tac)
       CL_Model_sat_of_spineFit >> fs [CL_Semantics_Sat_nil]) >>
  `CL_Semantics_SumFieldsOkB L w (CL_Semantics_consList ts rho)
    (CL_Semantics_uChains [DROP nP ds])` by
    (simp [CL_Semantics_SumFieldsOkB_def, CL_Semantics_uChains_def] >>
     irule CL_Semantics_FieldsOkB_append_idxEq >> simp [CL_Semantics_EqsOk_def] >>
     first_x_assum irule >> FIRST_ASSUM ACCEPT_TAC) >>
  drule_then (qspecl_then [`w`, `0`] mp_tac) CL_Semantics_sumMkAV_fold >>
  asm_rewrite_tac [] >>
  disch_then (qspecl_then [`TAKE nP ds`, `DROP nP ds`,
    `CL_Semantics_uChains [DROP nP ds]`, `rho`, `ts`, `fs`] mp_tac) >>
  qpat_x_assum `MAP _ (COUNT_LIST nF) = fs` (fn th => REWRITE_TAC [th]) >>
  fs [CL_Semantics_uChains_getElemQ, oEL_def]
QED

(* Lean: ConLeche.Model.fixEntryEtaFitCore  Model_Inductives_FixKit.lean:1074 *)
Theorem CL_Model_fixEntryEtaFitCore:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (nP:num) (nF:num) (pps:CL_Term_Term list) (ds:CL_Term_Term list) (L1:CL_Term_Term) (B:CL_Term_Term) (rho:num -> 'V).
       LENGTH ds = nP + nF ==>
       LENGTH pps = nP ==>
       (!(rho1:num -> 'V).
          CL_Semantics_Sat L (REVERSE pps) rho1 <=> CL_Semantics_Sat L (REVERSE (TAKE nP ds)) rho1) ==>
       (!(rho1:num -> 'V) (ts:'V list).
          CL_Semantics_SpineFit L rho1 pps ts ==>
          FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho1 L1) ts =
            CL_SetTheory_Tower_sumSet L w
              (CL_Semantics_sumFibre L w (CL_Semantics_consList ts rho1)
                 [DROP nP ds ++ [CL_Semantics_idxEqAV []]])) ==>
       (!(ts:'V list) (x:'V).
          LENGTH ts = nP ==>
          CL_Semantics_SpineFit L rho pps ts ==>
          L.Mem x (FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho L1) ts) ==>
          x <> CL_SetTheory_pt L ==>
          (?(restC:'V).
             CL_Model_TeleFit L rho (CL_Semantics_mkPisAV ds B)
               (ts ++ MAP (\(j:num). CL_SetTheory_Tower_projS L (j + 1) x) (COUNT_LIST nF))
               restC)))
Proof
  rpt strip_tac >>
  `L.Mem x (CL_SetTheory_Tower_sumSet L w
    (CL_Semantics_sumFibre L w (CL_Semantics_consList ts rho)
      [DROP nP ds ++ [CL_Semantics_idxEqAV []]]))` by
    (qpat_x_assum `!rho1 ts1. CL_Semantics_SpineFit _ _ _ _ ==> FOLDL _ _ _ = _`
       (qspecl_then [`rho`, `ts`] mp_tac) >>
     asm_rewrite_tac [] >> disch_then (SUBST1_TAC o SYM) >> FIRST_ASSUM ACCEPT_TAC) >>
  Cases_on `w = 0`
  >- (fs [] >>
      drule_then (qspecl_then [`CL_Semantics_consList ts rho`, `DROP nP ds`, `x`] mp_tac)
        CL_Model_fixFibre_zero_elim >> fs []) >>
  drule_then (qspec_then `w` mp_tac) CL_Model_fixFibre_elim >>
  asm_rewrite_tac [] >>
  disch_then (qspecl_then [`CL_Semantics_consList ts rho`, `DROP nP ds`, `x`] mp_tac) >>
  asm_rewrite_tac [] >> strip_tac >>
  `LENGTH fs = nF` by
    (imp_res_tac CL_Semantics_SpineFit_length_eq >> fs []) >>
  `MAP (\j. CL_SetTheory_Tower_projS L (j + 1) x) (COUNT_LIST nF) = fs` by
    (qpat_x_assum `x = _` SUBST1_TAC >>
     qpat_x_assum `LENGTH fs = nF` (SUBST1_TAC o SYM) >>
     irule eta_projections_local >> FIRST_ASSUM ACCEPT_TAC) >>
  `CL_Semantics_SpineFit L rho (TAKE nP ds) ts` by
    (mp_tac (Q.SPECL [`L`, `nP`, `nF`, `pps`, `ds`, `rho`, `ts`] eta_parameters_local) >>
     asm_rewrite_tac []) >>
  `CL_Semantics_SpineFit L rho ds (ts ++ fs)` by
    (drule_then (qspecl_then [`TAKE nP ds`, `ts`, `DROP nP ds`, `fs`, `rho`] mp_tac)
       CL_Semantics_SpineFit_append >> fs []) >>
  asm_rewrite_tac [] >>
  drule_then (qspecl_then [`B`, `ds`, `rho`, `ts ++ fs`] mp_tac)
    CL_Model_teleFit_mkPisAV_of_spineFit >>
  asm_rewrite_tac [] >> metis_tac []
QED
