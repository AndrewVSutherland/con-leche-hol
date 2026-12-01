Theory CL3_Model_Inductives_FixKit_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Verify_Denote CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CLT_SetTheory_Derive_Sigma CLT_SetModel_TupleTower CLT_SetTheory_Derive_Omega CL_SetTheory_Derive_Sigma_1
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_SetModel_TaggedSum_1 CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TupleTower_1
  CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5
  CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9
  CL3_Model_Inductives_StructEntryKit_1 CL3_Model_Inductives_StructEntryKit_2
  CL3_Model_Inductives_StructEntryKit_3 CL3_Model_Inductives_StructEntryKit_4
  CL3_Model_Inductives_StructEntryKit_5 CL3_Model_Inductives_StructEntryKit_6
  CL3_Model_Inductives_StructEntryKit_7 CL3_Model_Inductives_StructEntryKit_8
  CL3_Model_Inductives_StructEntryKit_9 CL3_Semantics_Interp_1 CL3_Model_Inductives_FixKit_1
  CL3_Model_Inductives_FixKit_2 CL3_Model_Inductives_FixKit_3 CL3_Model_Inductives_FixKit_5
  CL3_Model_Inductives_FixKit_6 CL3_Model_Inductives_FixKit_7 CL3_Model_Inductives_FixKit_8
  CL3_Model_Inductives_FixKit_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.wellDenoted_projNV_succ_fibre  Model_Inductives_FixKit.lean:779 *)
Theorem CL_Model_wellDenoted_projNV_succ_fibre:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (i:num) (rho':num -> 'V) (rho:num -> 'V) (Fs:CL_Term_Term list) (e:CL_Term_Term).
       (w <> 0 ==> CL_Semantics_FieldsOkB L w rho' Fs) ==>
       CL_Semantics_WellDenoted L rho e ==>
       L.Mem (CL_Semantics_interp L rho e)
         (CL_SetTheory_Tower_sumSet L w (CL_Semantics_sumFibre L w rho' [Fs ++ [CL_Semantics_idxEqAV []]])) ==>
       i < LENGTH Fs ==>
       CL_Semantics_WellDenoted L rho (CL_Verify_projNV (i + 1) e))
Proof
  rpt strip_tac >>
  simp [GSYM ADD1, CL_Verify_projNV_def] >>
  Cases_on `w = 0` >-
   (gvs [] >>
    `CL_Semantics_interp L rho e = CL_SetTheory_pt L` by
      metis_tac [CL_Model_fixFibre_zero_elim] >>
    irule CL_Model_wellDenoted_projNV_pt >>
    simp [CL_Semantics_interp_snd, CL_SetTheory_ssnd_pt] >>
    metis_tac [CL_Model_wellDenoted_proj1_pt]) >>
  `CL_Semantics_FieldsBound L w rho' (Fs ++ [CL_Semantics_idxEqAV []])` by
    metis_tac [CL_Model_fieldsBound_append_idxEq] >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_snd e)` by
    metis_tac [CL_Model_wellDenoted_proj1_sum] >>
  drule_then (qspec_then `w` mp_tac) CL_Model_fixFibre_elim >>
  simp [] >>
  disch_then (qspecl_then [`rho'`, `Fs`, `CL_Semantics_interp L rho e`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `CL_Semantics_interp L rho (CL_Term_Term_snd e) =
    CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])` by
    simp [CL_Semantics_interp_snd, CL_SetTheory_Tower_inj_def, CL_SetTheory_ssnd_spair] >>
  drule_then
    (qspecl_then
       [`w`, `i`, `Fs ++ [CL_Semantics_idxEqAV []]`, `rho'`,
        `CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])`,
        `CL_Term_Term_snd e`, `rho`] mp_tac)
    CL_Model_wellDenoted_projNV_tower >>
  gs []
QED
