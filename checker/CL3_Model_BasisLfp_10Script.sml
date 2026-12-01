Theory CL3_Model_BasisLfp_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pt CL_SetTheory_Derive_Empty_1 CL_SetTheory_Derive_Pt_1 CLT_Term_Syntax
  CLT_SetTheory_Derive_TypeU CL_SetTheory_Core_1 CLT_SetTheory_Core CL_SetTheory_Derive_Universe_1
  CLT_SetTheory_Derive_Omega CLT_Kernel_Name CLT_SetTheory_Basic CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Sep_1 CL_SetTheory_Derive_Univ_1 CLT_Semantics_WellDenoted
  CLT_SetModel_Value CL_Semantics_WellDenoted_1 CLT_SetTheory_Derive_Empty CL_SetTheory_Derive_Tg_1
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Sep CLT_SetTheory_Derive_Tg CL3_SetTheory_Derive_Tg_1
  CL3_SetTheory_Derive_TypeU_1 CL3_SetTheory_Derive_TypeU_2 CL3_SetTheory_Derive_Universe_1
  CL3_SetTheory_Derive_Omega_1 CL3_SetTheory_Derive_Omega_2 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3
  CL3_SetModel_Value_4 CL3_Model_BasisLfp_1 CL3_Model_BasisLfp_2 CL3_Model_BasisLfp_3 CL3_Model_BasisLfp_4
  CL3_Model_BasisLfp_5 CL3_Model_BasisLfp_6 CL3_Model_BasisLfp_7 CL3_Model_BasisLfp_8 CL3_Model_BasisLfp_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem natF_strictU_one:
  !L SS. CL_SetTheory L ==>
    L.Mem SS (CL_SetTheory_strictU L 1) ==>
    L.Mem (CL_Model_natF L SS) (CL_SetTheory_strictU L 1)
Proof
  rpt strip_tac >>
  `L.Mem SS (CL_SetTheory_tg L 1)` by
    metis_tac [CL_SetTheory_mem_tg_of_mem_strictU] >>
  `CL_IsTGUniverse L.Mem (CL_SetTheory_tg L 1)` by
    simp [CL_SetTheory_tg_isTGUniverse] >>
  `L.Mem (CL_SetTheory_empty L) (CL_SetTheory_tg L 1)` by
    metis_tac [CL_IsTGUniverse_empty_mem] >>
  `L.Mem (L.image (CL_SetTheory_vsucc L) SS) (CL_SetTheory_tg L 1)` by
    (irule CL_IsTGUniverse_image_mem >> simp [] >> rpt strip_tac >>
     `L.Mem x (CL_SetTheory_tg L 1)` by metis_tac [CL_IsTGUniverse_transitive] >>
     rw [CL_SetTheory_vsucc_def] >>
     `L.Mem (CL_SetTheory_sing L x) (CL_SetTheory_tg L 1)` by
       metis_tac [CL_IsTGUniverse_sing_mem] >>
     metis_tac [CL_IsTGUniverse_binUnion_mem]) >>
  simp [CL_SetTheory_mem_strictU_pos, CL_SetTheory_Strict_def] >>
  rpt conj_tac
  >- (rw [CL_Model_natF_def] >>
      `L.Mem (L.upair (CL_SetTheory_empty L) (CL_SetTheory_empty L))
             (CL_SetTheory_tg L 1)` by metis_tac [CL_IsTGUniverse_upair_mem] >>
      metis_tac [CL_IsTGUniverse_sUnion_mem, CL_IsTGUniverse_upair_mem])
  >- (`L.Mem (CL_SetTheory_empty L) (CL_Model_natF L SS)` by
        simp [CL_Model_mem_natF] >>
      metis_tac [CL_SetTheory_mem_pt, CL_SetTheory_empty_mem_ptTag,
                 CL_SetTheory_not_mem_empty])
  >- (simp [CL_Model_mem_natF] >>
      metis_tac [CL_SetTheory_pt_ne_empty, CL_Model_vsucc_ne_pt])
QED

Theorem natFits_spine_one:
  !L SS rhop j fs. j < 2 ==>
    (CL_Model_natFits L SS j fs <=>
     CL_Semantics_SpineFit L (CL_Semantics_cons SS rhop) (CL_Model_natFlds j) fs)
Proof
  rpt strip_tac >> `j = 0 \/ j = 1` by decide_tac >>
  fs [CL_Model_natFits_def, CL_Model_natFlds_def] >>
  Cases_on `fs` >> simp [CL_Semantics_SpineFit_def, CL_Semantics_interp_def,
                         CL_Semantics_cons_def] >>
  Cases_on `t` >> simp [CL_Semantics_SpineFit_def]
QED

(* Lean: ConLeche.Model.natLfp_clause  Model_BasisLfp.lean:310 *)
Theorem CL_Model_natLfp_clause:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (nm:CL_Name) (zn:CL_Name) (sn:CL_Name).
       (!(psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_interp L rho (acval nm psi) = CL_SetTheory_omega L) ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_interp L rho (acval zn psi) = CL_SetTheory_empty L) ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_interp L rho (acval sn psi) = CL_SetModel_natSuccV L) ==>
       CL_Model_LfpClause L acval (CL_Model_natLfp L nm zn sn))
Proof
  rpt strip_tac >> rw [CL_Model_natLfp_def] >>
  qpat_assum `CL_SetTheory L` (fn th =>
    match_mp_tac (PURE_REWRITE_RULE [AND_IMP_INTRO] (Q.SPECL [`nm`, `\psi. 1`, `CL_Model_natF L`,
                          `CL_Model_natFits L`, `CL_Model_natInj L`, `2`,
                          `\j. if j = 0 then zn else sn`, `CL_Model_natFlds`,
                          `acval`, `\psi. CL_SetTheory_omega L`]
                  (MATCH_MP CL_Model_lfp0_clause th)))) >>
  simp [] >> rpt conj_tac
  >- simp [natF_strictU_one]
  >- (simp [CL_Model_mem_natF, CL_Model_natFits_def, CL_Model_natInj_def,
            CL_List_headD_def] >> rpt gen_tac >> eq_tac >> rpt strip_tac
      >- (qexistsl_tac [`0`, `[]`] >> simp [])
      >- (qexistsl_tac [`1`, `[m]`] >> simp [CL_List_headD_def])
      >> gvs [CL_List_headD_def] >> metis_tac [])
  >- (drule_then (qspec_then `0` mp_tac) CL_SetTheory_omega_mem_strictU_succ >> simp [])
  >- (simp [CL_SetTheory_Subset_def, CL_Model_mem_natF] >>
      metis_tac [CL_SetTheory_empty_mem_omega, CL_SetTheory_vsucc_mem_omega])
  >- (rpt strip_tac >> irule CL_SetTheory_omega_subset_inductive >>
      simp [CL_SetTheory_Inductive_def] >>
      qpat_x_assum `CL_SetTheory_Subset L (CL_Model_natF L SS) SS`
        (assume_tac o REWRITE_RULE [CL_SetTheory_Subset_def]) >>
      conj_tac
      >- (first_x_assum match_mp_tac >> simp [CL_Model_mem_natF])
      >- (rpt strip_tac >> first_x_assum match_mp_tac >>
          simp [CL_Model_mem_natF] >> metis_tac []))
  >- (rpt gen_tac >> Cases_on `j < 2` >> simp [natFits_spine_one] >>
      `j <> 0 /\ j <> 1` by decide_tac >> simp [CL_Model_natFits_def])
  >- (rpt strip_tac >>
      `j = 0 \/ j = 1` by decide_tac >> `j' = 0 \/ j' = 1` by decide_tac >>
      gvs [CL_Model_natFlds_def, CL_Model_natInj_def] >>
      TRY (metis_tac [CL_SetTheory_vsucc_ne_empty] >> NO_TAC) >>
      Cases_on `fs` >> Cases_on `fs'` >>
      gvs [LENGTH_NIL, CL_List_headD_def] >> metis_tac [CL_Model_vsucc_inj])
  >- (rw [CL_Model_natInj_def] >> metis_tac [CL_SetTheory_pt_ne_empty, CL_Model_vsucc_ne_pt])
  >- (rpt strip_tac >>
      `CL_Model_natFits L (CL_SetTheory_omega L) j fs` by metis_tac [natFits_spine_one] >>
      gvs [CL_Model_natFits_def, CL_Model_natInj_def, CL_List_headD_def,
           CL_SetModel_natSuccV_app, CL_SetTheory_natsucc_def])
  >- (rpt strip_tac >> Cases_on `j = 0` >>
      simp [CL_Model_natFlds_def, CL_Semantics_FieldsOkB_def,
          CL_Semantics_WellDenoted_bvar, CL_Semantics_interp_def,
          CL_Semantics_cons_def] >> metis_tac [CL_SetTheory_IsTy_of_mem_univ])
  >- (qexists_tac `CL_SetTheory_unitSet L` >> simp [CL_SetTheory_unitSet_mem_tg] >>
      rw [CL_Model_natFits_def]
      >- (qexistsl_tac [`CL_SetTheory_empty L`, `\b. CL_SetTheory_empty L`] >>
          simp [CL_SetTheory_empty_subset, CL_SetTheory_not_mem_empty])
      >- (qexistsl_tac [`CL_SetTheory_unitSet L`, `\b. m`] >>
          simp [CL_SetTheory_Subset_def] >> metis_tac [CL_SetTheory_pt_mem_unitSet]))
QED
