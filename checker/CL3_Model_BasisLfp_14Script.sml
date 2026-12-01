Theory CL3_Model_BasisLfp_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CL_SetTheory_Derive_Empty_1 CL_SetTheory_Derive_Pt_2 CLT_Term_Syntax
  CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Pt CLT_Kernel_Name CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Univ_1 CLT_Semantics_WellDenoted
  CL_Semantics_Interp_1 CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Core CLT_Semantics_Sat
  CL_Semantics_WellDenoted_1 CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_Tg
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetTheory_Derive_TypeU_1
  CL3_SetTheory_Derive_TypeU_2 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_SetModel_Access_1 CL3_SetModel_Access_3
  CL3_SetModel_Access_5 CL3_SetModel_Access_7 CL3_SetModel_Access_9 CL3_SetTheory_Derive_LfpFam_1
  CL3_SetTheory_Derive_LfpFam_2 CL3_SetTheory_Derive_LfpFam_3 CL3_Model_BasisLfp_1 CL3_Model_BasisLfp_2
  CL3_Model_BasisLfp_3 CL3_Model_BasisLfp_4 CL3_Model_BasisLfp_5 CL3_Model_BasisLfp_6 CL3_Model_BasisLfp_7
  CL3_Model_BasisLfp_8 CL3_Model_BasisLfp_9 CL3_Model_BasisLfp_10 CL3_Model_BasisLfp_11 CL3_Model_BasisLfp_12
  CL3_Model_BasisLfp_13 CL3_SetTheory_Derive_LfpTuple_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem eqLfp_projections[local]:
  (CL_Model_eqLfp L nm cn lv).k = 1 /\
  (CL_Model_eqLfp L nm cn lv).N = 1 /\
  (CL_Model_eqLfp L nm cn lv).w psi = 0 /\
  (CL_Model_eqLfp L nm cn lv).params psi = [CL_Term_Term_sort (lv psi); CL_Term_Term_bvar 0] /\
  (CL_Model_eqLfp L nm cn lv).pars c psi = [CL_Term_Term_sort (lv psi); CL_Term_Term_bvar 0] /\
  (CL_Model_eqLfp L nm cn lv).ids c psi = [CL_Term_Term_bvar 1] /\
  (CL_Model_eqLfp L nm cn lv).u c psi = lv psi /\
  (CL_Model_eqLfp L nm cn lv).Phi psi rhop X c =
      CL_SetTheory_famOf L (CL_Model_eqFib L rhop)
        (CL_Semantics_idxSet L (lv psi) rhop [CL_Term_Term_bvar 1]) /\
  (CL_Model_eqLfp L nm cn lv).inj psi c j fs = CL_SetTheory_pt L /\
  (CL_Model_eqLfp L nm cn lv).nctors c = 1 /\
  (CL_Model_eqLfp L nm cn lv).ctorName c j = cn /\
  (CL_Model_eqLfp L nm cn lv).fields psi c j = [] /\
  (CL_Model_eqLfp L nm cn lv).resIdx psi c j = [CL_Term_Term_bvar 1] /\
  CL_Model_LfpDatum_member (CL_Model_eqLfp L nm cn lv) 0 = nm
Proof
  simp [CL_Model_eqLfp_def, CL_Model_LfpDatum_member_def, CL_List_getD_def,
        CL_Option_getD_def, oEL_def]
QED

Theorem eqLfp_frame_one[local]:
  CL_Model_LfpDatum_frame L (CL_Model_eqLfp L nm cn lv) psi rhop X 1 = rhop 0
Proof
  simp [CL_Model_LfpDatum_frame_def, eqLfp_projections, GSYM ONE,
        EVAL ``COUNT_LIST 1``, CL_Semantics_consList_cons, CL_Semantics_consList_nil,
        numLib.SUC_RULE CL_Semantics_cons_def]
QED

Theorem eqLfp_hfits[local]:
  CL_SetTheory L ==>
  (CL_Model_LfpDatum_HFits L (CL_Model_eqLfp L nm cn lv) psi rhop X t c j fs <=>
    j = 0 /\ fs = [] /\ rhop 0 = CL_SetTheory_Tower_projS L 0 t)
Proof
  strip_tac >> Cases_on `fs = []` >>
  gvs [CL_Model_LfpDatum_HFits_def, eqLfp_projections, CL_Model_spineFit_nil_iff,
       CL_Semantics_consList_nil, eqLfp_frame_one, CL_Semantics_interp_def, oEL_def]
QED

Theorem eqLfp_sat_params[local]:
  CL_Semantics_Sat L [CL_Term_Term_bvar 0; CL_Term_Term_sort u] rhop ==>
  L.Mem (rhop 1) (CL_SetTheory_univ L u) /\ L.Mem (rhop 0) (rhop 1)
Proof
  simp [CL_Semantics_Sat_def] >> disch_then (fn th =>
    mp_tac (Q.SPECL [`1`, `CL_Term_Term_sort u`] th) >>
    mp_tac (Q.SPECL [`0`, `CL_Term_Term_bvar 0`] th)) >>
  simp [oEL_def, CL_Semantics_interp_def]
QED

(* Lean: ConLeche.Model.eqLfp_clause  Model_BasisLfp.lean:495 *)
Theorem CL_Model_eqLfp_clause:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nm:CL_Name) (cn:CL_Name) (lv:(CL_Name -> num) -> num) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       (!(psi:CL_Name -> num) (rho:num -> 'V) (A:'V) (a:'V) (b:'V).
          L.Mem A (CL_SetTheory_univ L (lv psi)) ==>
          L.Mem a A ==>
          L.Mem b A ==>
          FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho (acval nm psi)) [A; a; b] =
            CL_SetTheory_eqv L a b) ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_interp L rho (acval cn psi) = CL_SetTheory_pt L) ==>
       CL_Model_LfpClause L acval (CL_Model_eqLfp L nm cn lv))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  simp [CL_Model_LfpClause_def, eqLfp_projections, CL_Model_LfpDatum_idx_def,
        CL_SetTheory_MapsTuple_def, CL_SetTheory_InTupleSpace_def,
        CL_Model_LfpResIdxFit_def] >> rpt conj_tac
  >- (rpt strip_tac >> drule eqLfp_sat_params >> strip_tac >>
      simp [CL_Semantics_IdxOk_def, CL_Semantics_FieldsOkB_def, CL_Semantics_FieldsBound_def,
            CL_Semantics_interp_def, CL_Semantics_WellDenoted_def] >> metis_tac [CL_SetTheory_IsTy_of_mem_univ])
  >- (rpt strip_tac >> irule CL_SetTheory_famOf_mem_famSpace >>
      simp [CL_SetTheory_strictU_zero, CL_Model_eqFib_def, CL_SetTheory_truthVal_mem_univZero])
  >- (rpt strip_tac >> qexists_tac `CL_SetTheory_empty L` >>
      simp [CL_Model_LfpDatum_FitAcc_def, eqLfp_projections, eqLfp_hfits] >>
      rpt strip_tac >> qexistsl_tac [`CL_SetTheory_empty L`, `\b. (0, CL_SetTheory_pt L, CL_SetTheory_pt L)`] >>
      simp [CL_SetTheory_empty_subset, CL_SetTheory_not_mem_empty])
  >- (rpt strip_tac >>
      simp [CL_SetTheory_app_famOf, CL_Model_eqFib_def, CL_SetTheory_mem_truthVal, eqLfp_hfits])
  >- (rpt gen_tac >> Cases_on `ass` >> simp [CL_Semantics_SpineFit_def] >>
      rename1 `CL_Semantics_consList (A :: rest) rho` >> Cases_on `rest` >> simp [CL_Semantics_SpineFit_def] >>
      rename1 `CL_Semantics_consList (A :: a :: tail) rho` >> Cases_on `tail` >> simp [CL_Semantics_SpineFit_def] >>
      Cases_on `is` >> simp [CL_Semantics_SpineFit_def] >>
      rename1 `CL_Semantics_tupW L (lv psi) (b :: tail)` >> Cases_on `tail` >> simp [CL_Semantics_SpineFit_def] >>
      rpt strip_tac >>
      `L.Mem (CL_Semantics_tupW L (lv psi) [b])
         (CL_Semantics_idxSet L (lv psi) (CL_Semantics_consList [A;a] rho) [CL_Term_Term_bvar 1])`
        by (irule CL_Semantics_tupW_mem >> simp [CL_Semantics_SpineFit_def]) >>
      `L.Mem A (CL_SetTheory_univ L (lv psi)) /\ L.Mem a A /\ L.Mem b A`
        by fs [CL_Semantics_interp_def, CL_Semantics_consList_cons, CL_Semantics_consList_nil,
               numLib.SUC_RULE CL_Semantics_cons_def] >>
      simp [CL_Model_app_eqLfp_carrier, CL_Model_eqFib_tupW] >>
      qpat_x_assum `!psi rho A a b. _` (qspecl_then [`psi`, `rho`, `A`, `a`, `b`] mp_tac) >> simp [])
  >- (simp [CL_Semantics_foldl_app_pt'])
  >- (rpt strip_tac >> drule eqLfp_sat_params >> strip_tac >>
      gvs [CL_Model_spineFit_nil_iff, CL_Semantics_consList_nil, CL_Semantics_interp_def,
           eqLfp_frame_one, CL_Semantics_SpineFit_def])
QED
