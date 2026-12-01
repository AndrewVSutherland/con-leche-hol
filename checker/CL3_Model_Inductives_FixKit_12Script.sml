Theory CL3_Model_Inductives_FixKit_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs CLT_Semantics_WellDenoted
  CLT_SetTheory_Core CLT_Semantics_Tower_TowerKit CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_StructEntryKit_1 CL3_Model_Inductives_StructEntryKit_2
  CL3_Model_Inductives_StructEntryKit_3 CL3_Model_Inductives_StructEntryKit_4
  CL3_Model_Inductives_StructEntryKit_5 CL3_Model_Inductives_StructEntryKit_6
  CL3_Model_Inductives_StructEntryKit_7 CL3_Model_Inductives_StructEntryKit_8
  CL3_Model_Inductives_StructEntryKit_9 CL3_SetModel_TaggedSum_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2
  CL3_Model_Inductives_FixKit_3 CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6
  CL3_Model_Inductives_FixKit_7 CL3_Model_Inductives_FixKit_8 CL3_Model_Inductives_FixKit_9
  CL3_Model_Inductives_FixKit_10 CL3_Model_Inductives_FixKit_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.fixEntry_zero_pt  Model_Inductives_FixKit.lean:809 *)
Theorem CL_Model_fixEntry_zero_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nP:num) (pps:CL_Term_Term list) (ds:CL_Term_Term list) (L1:CL_Term_Term).
       LENGTH pps = nP ==>
       (?(B:CL_Term_Term). L1 = CL_Semantics_mkLamsAV pps B) ==>
       (!(rho:num -> 'V) (ts:'V list).
          CL_Semantics_SpineFit L rho pps ts ==>
          FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho L1) ts =
            CL_SetTheory_Tower_sumSet L 0
              (CL_Semantics_sumFibre L 0 (CL_Semantics_consList ts rho)
                 [DROP nP ds ++ [CL_Semantics_idxEqAV []]])) ==>
       (!(rho:num -> 'V) (vs:CL_Term_Term list) (x:CL_Term_Term).
          LENGTH vs = nP ==>
          CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN L1 vs) ==>
          CL_Semantics_interp L rho (CL_Term_Term_mkAppN L1 vs) <> CL_SetTheory_pt L ==>
          L.Mem (CL_Semantics_interp L rho x) (CL_Semantics_interp L rho (CL_Term_Term_mkAppN L1 vs)) ==>
          CL_Semantics_interp L rho x = CL_SetTheory_pt L))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> rpt disch_tac >>
  rpt gen_tac >> rpt disch_tac >>
  qpat_x_assum `?B. _` (qx_choose_then `B` assume_tac) >>
  `CL_Semantics_SpineFit L rho pps (MAP (CL_Semantics_interp L rho) vs)` by
    (drule CL_Model_spineFit_of_wellDenoted_mkAppN_lam >>
     disch_then (qspecl_then [`pps`, `B`, `L1`, `vs`, `rho`, `rho`] mp_tac) >>
     simp []) >>
  drule CL_Model_interp_mkAppN_foldl >>
  disch_then (qspecl_then [`rho`, `vs`, `L1`] assume_tac) >>
  qpat_x_assum `!rho ts. _` (qspecl_then [`rho`, `MAP (CL_Semantics_interp L rho) vs`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_tac >>
  qpat_x_assum `L.Mem _ _` mp_tac >> simp [] >>
  drule CL_Model_fixFibre_zero_elim >>
  disch_then (qspecl_then [`CL_Semantics_consList (MAP (CL_Semantics_interp L rho) vs) rho`,
                          `DROP nP ds`, `CL_Semantics_interp L rho x`] mp_tac) >>
  metis_tac []
QED
