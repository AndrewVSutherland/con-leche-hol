Theory CL3_Semantics_Tower_SumTower_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax CLT_Term_Const CLT_Prelude
  CLT_SetModel_Value CLT_SetTheory_Derive_Omega CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CLT_Semantics_WellDenoted CLT_SetTheory_Basic CLT_SetModel_Ops CL_SetModel_Ops_1
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Pt
  CL_SetTheory_Derive_Univ_1 CLT_SetTheory_Derive_TypeU CL3_SetModel_TaggedSum_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2
  CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_SetTheory_Basic_1
  CL3_SetTheory_Derive_Univ_1 CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3
  CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7
  CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.sumBodyAVPos_interp  Semantics_Tower_SumTower.lean:694 *)
Theorem CL_Semantics_sumBodyAVPos_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(rho:num -> 'V) (Fss:CL_Term_Term list list).
          CL_Semantics_SumFieldsOkB L w rho Fss ==>
          CL_Semantics_interp L rho (CL_Semantics_sumBodyAVPos w Fss) =
            CL_SetTheory_Tower_sumSet L w (CL_Semantics_sumFibre L w rho Fss)))
Proof
  rpt strip_tac >>
  drule_then (qspecl_then [`w`, `rho`, `Fss`] drule) CL_Semantics_sumFibreLam_eq >>
  disch_then (fn th =>
    simp [CL_Semantics_sumBodyAVPos_def, th,
          List.nth (CONJUNCTS CL_Semantics_interp_def, 3)]) >>
  simp [List.nth (CONJUNCTS CL_Semantics_interp_def, 2),
        CL_Semantics_natAV_def, CL_SetModel_bval_def, CL_Term_lv_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_def] >>
  drule_then (qspecl_then [`w`, `rho`, `Fss`] drule) CL_Semantics_case_fibre >>
  strip_tac >>
  qabbrev_tac `FF = \k. CL_Semantics_interp L (CL_Semantics_cons k rho)
    (CL_Semantics_caseAVAt w (MAP (CL_Semantics_towerBodyAV w) Fss) 1 (CL_Term_Term_bvar 0))` >>
  `L.Mem (CL_SetModel_lamR L (w + 1) (CL_SetTheory_omega L) FF)
     (CL_SetModel_psigmaFibreSpace L w (CL_SetTheory_omega L))` by
    (irule CL_SetModel_lamR_mem_psigmaFibreSpace >>
     simp [Abbr `FF`] >> conj_tac
     >- metis_tac [] >>
     qexists_tac `CL_SetTheory_natzero L` >> simp [CL_SetTheory_natzero_mem]) >>
  simp [CL_SetModel_psigmaV_app, CL_Semantics_omega_mem_univ_pos,
        MAX_IDEM, CL_SetTheory_Tower_sumSet_def] >>
  irule CL_SetTheory_sigma_congr >>
  simp [CL_SetModel_app_lamR_pos, Abbr `FF`] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.sumBodyAV_interp  Semantics_Tower_SumTower.lean:711 *)
Theorem CL_Semantics_sumBodyAV_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (rho:num -> 'V) (Fss:CL_Term_Term list list).
       CL_Semantics_SumFieldsOkB L w rho Fss ==>
       CL_Semantics_interp L rho (CL_Semantics_sumBodyAV w Fss) =
         CL_SetTheory_Tower_sumSet L w (CL_Semantics_sumFibre L w rho Fss))
Proof
  rpt strip_tac >> Cases_on `w = 0` >>
  gvs [CL_Semantics_sumBodyAV_zero, CL_Semantics_sumBodyAV_pos,
       CL_Semantics_sqSumBodyAV_interp, CL_Semantics_sumBodyAVPos_interp]
QED

(* Lean: ConLeche.Semantics.sumSet_univ_of_okB  Semantics_Tower_SumTower.lean:719 *)
Theorem CL_Semantics_sumSet_univ_of_okB:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (rho:num -> 'V) (Fss:CL_Term_Term list list).
       CL_Semantics_SumFieldsOkB L w rho Fss ==>
       L.Mem (CL_SetTheory_Tower_sumSet L w (CL_Semantics_sumFibre L w rho Fss)) (CL_SetTheory_univ L w))
Proof
  rpt strip_tac >> Cases_on `w = 0`
  >- gvs [CL_SetTheory_univ_zero, CL_SetTheory_Tower_sumSet_zero_mem_univZero] >>
  irule CL_SetTheory_Tower_sumSet_mem_univ >> simp [] >>
  gen_tac >> simp [CL_Semantics_sumFibre_def] >>
  Cases_on `oEL i Fss` >> simp [CL_SetTheory_empty_mem_univ] >>
  irule CL_Semantics_towerSet_univ_teleOfFields >> simp [] >>
  irule CL_Semantics_FieldsOkB_toBound >>
  fs [CL_Semantics_SumFieldsOkB_def, oEL_EQ_EL] >>
  metis_tac [MEM_EL]
QED

(* Lean: ConLeche.Semantics.sumSet_strictU_of_okB  Semantics_Tower_SumTower.lean:731 *)
Theorem CL_Semantics_sumSet_strictU_of_okB:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (rho:num -> 'V) (Fss:CL_Term_Term list list).
       CL_Semantics_SumFieldsOkB L w rho Fss ==>
       L.Mem (CL_SetTheory_Tower_sumSet L w (CL_Semantics_sumFibre L w rho Fss)) (CL_SetTheory_strictU L w))
Proof
  rpt strip_tac >> irule CL_SetTheory_mem_strictU_of_univ >>
  simp [CL_Semantics_sumSet_univ_of_okB, CL_SetTheory_Tower_strict_sumSet]
QED
