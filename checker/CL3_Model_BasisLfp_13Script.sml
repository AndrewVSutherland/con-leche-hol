Theory CL3_Model_BasisLfp_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CLT_Semantics_Interp CLT_SetTheory_Derive_Pt CLT_Kernel_Name CLT_SetTheory_Derive_Univ
  CL_SetTheory_Derive_Pt_2 CLT_SetTheory_Derive_Sigma CLT_SetTheory_Core CL_SetTheory_Derive_Sigma_1
  CL_SetTheory_Derive_Univ_1 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2
  CL3_Model_BasisLfp_1 CL3_Model_BasisLfp_2 CL3_Model_BasisLfp_3 CL3_Model_BasisLfp_4 CL3_Model_BasisLfp_5
  CL3_Model_BasisLfp_6 CL3_Model_BasisLfp_7 CL3_Model_BasisLfp_8 CL3_Model_BasisLfp_9 CL3_Model_BasisLfp_10
  CL3_Model_BasisLfp_11 CL3_Model_BasisLfp_12
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.eqFib_tupW  Model_BasisLfp.lean:478 *)
Theorem CL_Model_eqFib_tupW:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(lv:(CL_Name -> num) -> num) (psi:CL_Name -> num) (rho:num -> 'V) (A:'V) (a:'V) (b:'V).
       L.Mem A (CL_SetTheory_univ L (lv psi)) ==>
       L.Mem a A ==>
       L.Mem b A ==>
       CL_Model_eqFib L (CL_Semantics_consList [A; a] rho) (CL_Semantics_tupW L (lv psi) [b]) =
         CL_SetTheory_eqv L a b)
Proof
  rpt strip_tac >>
  simp [CL_Model_eqFib_def, CL_SetTheory_eqv_def,
        CL_Semantics_consList_def, CL_Semantics_cons_def,
        CL_SetTheory_Tower_projS_def] >>
  Cases_on `lv psi = 0`
  >- (fs [CL_SetTheory_univ_zero] >>
      `a = CL_SetTheory_pt L /\ b = CL_SetTheory_pt L` by
        metis_tac [CL_SetTheory_univ_zero, CL_SetTheory_eq_pt_of_mem_univZero] >>
      gvs [CL_Semantics_tupW_zero, CL_SetTheory_sfst_pt])
  >> gvs [CL_Semantics_tupW_pos, CL_SetTheory_Tower_mkTower_def,
          CL_SetTheory_sfst_spair]
QED
