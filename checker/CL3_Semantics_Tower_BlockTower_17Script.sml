Theory CL3_Semantics_Tower_BlockTower_17
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CLT_SetModel_Ops CL_Semantics_Interp_1 CLT_Term_Syntax CLT_Verify_Denote
  CLT_SetTheory_Derive_Pt CLT_SetModel_Value CL_SetModel_Ops_2 CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CL_SetTheory_Derive_Univ_1 CLT_Semantics_WellDenoted CL_Semantics_BasisOk_1 CLT_SetTheory_Core
  CL_Semantics_WellDenoted_1 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_SetModel_Value_1 CL3_SetModel_Value_2
  CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Semantics_BasisOk_1 CL3_Semantics_BasisOk_2 CL3_Semantics_BasisOk_3 CL3_Semantics_Tower_BlockTower_1
  CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_4
  CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6 CL3_Semantics_Tower_BlockTower_7
  CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9 CL3_Semantics_Tower_BlockTower_10
  CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12 CL3_Semantics_Tower_BlockTower_13
  CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15 CL3_Semantics_Tower_BlockTower_16
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.holeTmAV_wellDenoted  Semantics_Tower_BlockTower.lean:1339 *)
Theorem CL_Semantics_holeTmAV_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (w:num) (rhop:num -> 'V) (uf:num -> num) (Idss:num -> CL_Term_Term list).
       CL_Semantics_BlockIdxOk L k uf rhop Idss ==>
       (!(m:num).
          m < k ==>
          (!(Y:'V).
             L.Mem Y (CL_Semantics_famsSpaceB L k w rhop uf Idss) ==>
             (!(t:'V).
                CL_Semantics_WellDenoted L (CL_Semantics_cons t (CL_Semantics_cons Y rhop))
                  (CL_Semantics_holeTmAV (uf m) m (Idss m))))))
Proof
  rpt strip_tac >>
  qabbrev_tac `rho = CL_Semantics_cons t (CL_Semantics_cons Y rhop)` >>
  `CL_Semantics_shiftE 2 0 rho = rhop` by
    (qunabbrev_tac `rho` >>
     simp [CL_Semantics_shiftE_def, FUN_EQ_THM, CL_Semantics_cons_def,
           DECIDE ``!i:num. i + 2 = SUC (SUC i)``]) >>
  `!c. c < k ==> CL_Semantics_IdxOk L (uf c) rhop (Idss c)` by
    fs [CL_Semantics_BlockIdxOk_def] >>
  `CL_Semantics_IdxOk L (uf m) rhop (Idss m)` by metis_tac [] >>
  `CL_Semantics_FieldsOkB L (uf m) rho (CL_Semantics_liftFields 2 0 (Idss m)) /\
   CL_Semantics_FieldsBound L (uf m) rho (CL_Semantics_liftFields 2 0 (Idss m))` by
    fs [CL_Semantics_FieldsOkB_liftFields, CL_Semantics_fieldsBound_liftFields,
        CL_Semantics_IdxOk_def] >>
  `CL_Semantics_FieldsOkB L 0 rho (CL_Semantics_liftFields 2 0 (Idss m))` by
    metis_tac [CL_Semantics_FieldsOkB_zero_of] >>
  simp [CL_Semantics_holeTmAV_def] >>
  irule CL_Semantics_mkLamsAV_one_wellDenoted >>
  simp [] >>
  rpt strip_tac >>
  rename1 `CL_Semantics_SpineFit L rho (CL_Semantics_liftFields 2 0 (Idss m)) vs` >>
  `LENGTH vs = LENGTH (Idss m)` by
    metis_tac [CL_Semantics_SpineFit_length_eq, CL_Semantics_liftFields_length] >>
  `CL_Semantics_SpineFit L rhop (Idss m) vs` by
    metis_tac [CL_Semantics_spineFit_liftFields] >>
  `CL_Semantics_consList vs rho (LENGTH (Idss m) + 1) = Y` by
    metis_tac [CL_Semantics_Xframe_X, markerTheory.Abbrev_def] >>
  `CL_Semantics_interp L (CL_Semantics_consList vs rho)
      (CL_Semantics_mkTowerGo (uf m) (CL_Semantics_liftFields 2 0 (Idss m))) =
    CL_Semantics_tupW L (uf m) vs` by
    (simp [CL_Semantics_tupW_def] >> irule CL_Semantics_mkTowerGo_interp >> simp []) >>
  `L.Mem (CL_Semantics_tupW L (uf m) vs) (CL_Semantics_idxSet L (uf m) rhop (Idss m))` by
    (irule CL_Semantics_tupW_mem >> simp []) >>
  `L.Mem (CL_SetTheory_Tower_projS L m Y)
     (CL_SetModel_piR L (w + 1) (CL_Semantics_idxSet L (uf m) rhop (Idss m))
       (\x. CL_SetTheory_univ L w))` by
    metis_tac [CL_SetModel_lfpFamSpace_eq_pos, CL_Semantics_projS_mem_famsSpaceB] >>
  simp [CL_Semantics_WellDenoted_app, CL_Semantics_projNV_interp,
        CL_Semantics_interp_bvar] >> rpt conj_tac
  >- (drule CL_Semantics_projNV_wellDenoted_ndTower >>
      disch_then (qspec_then `CL_Semantics_blockR k w uf` mp_tac) >>
      simp [CL_Semantics_blockR_ne_zero] >>
      disch_then (qspecl_then
        [`\c. CL_SetModel_lfpFamSpace L w (CL_Semantics_idxSet L (uf c) rhop (Idss c))`,
         `m`, `k`, `0`, `CL_Term_Term_bvar (LENGTH (Idss m) + 1)`,
         `CL_Semantics_consList vs rho`] mp_tac) >>
      simp [CL_Semantics_blockR_ne_zero, CL_Semantics_WellDenoted_bvar,
            CL_Semantics_interp_bvar, GSYM CL_Semantics_famsSpaceB_def] >>
      impl_tac
      >- (rpt strip_tac >> irule CL_Semantics_famSpace_mem_blockR >>
          simp [] >> metis_tac [CL_Semantics_idxTyAV_facts]) >>
      simp [])
  >- (irule CL_Semantics_mkTowerGo_wellDenoted >> simp []) >>
  drule CL_SetModel_appliesTo_of_mem_piR >>
  disch_then (qspecl_then [`(w:num) + 1`, `CL_Semantics_idxSet L (uf m) rhop (Idss m)`,
                           `CL_SetTheory_Tower_projS L m Y`, `CL_Semantics_tupW L (uf m) vs`,
                           `\x. CL_SetTheory_univ L w`] mp_tac) >>
  simp [] >> metis_tac [CL_SetTheory_IsTy_of_mem_univ, CL_Semantics_idxTyAV_facts]
QED
