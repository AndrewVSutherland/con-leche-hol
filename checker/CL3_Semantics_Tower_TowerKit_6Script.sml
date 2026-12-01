Theory CL3_Semantics_Tower_TowerKit_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_SetTheory_Derive_Pt_2 CLT_Term_Syntax CLT_Semantics_Interp CL_SetModel_Ops_1 CLT_SetTheory_Derive_Sigma
  CLT_SetTheory_Core CLT_SetModel_Ops CLT_SetTheory_Derive_Pt CL_Semantics_Interp_1 CL3_SetModel_TupleTower_1
  CLT_SetModel_Value CLT_Term_Const CLT_Prelude
  CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5
  CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9
  CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.sqBodyAV_interp  Semantics_Tower_TowerKit.lean:370 *)
Theorem CL_Semantics_sqBodyAV_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_interp L rho (CL_Semantics_sqBodyAV Fs) =
         CL_SetTheory_Tower_towerSet L 0 (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs))
Proof
  gen_tac >> disch_tac >> Induct_on `Fs`
  >- simp [CL_Semantics_sqBodyAV_def, CL_Semantics_teleOfFields_def,
           CL_SetTheory_Tower_towerSet_def, CL_Semantics_interp_def,
           CL_SetModel_bval_def, CL_Term_lv_def, CL_List_getD_def,
           CL_Option_getD_def, oEL_THM] >>
  simp [CL_Semantics_sqBodyAV_def, CL_Semantics_teleOfFields_def,
        CL_SetTheory_Tower_towerSet_def, CL_SetTheory_sigmaSet_zero,
        CL_Semantics_interp_negAV, CL_Semantics_interp_pi,
        CL_SetModel_piV_eq_zero, CL_SetTheory_truthVal_mem_univZero,
        CL_SetModel_piR_zero, CL_Semantics_exists_mem_truthVal] >>
  rpt gen_tac >> irule CL_SetTheory_truthVal_congr >> simp [] >>
  `!p. (!x. ~L.Mem x (CL_SetTheory_truthVal L p)) <=> ~p` by
    (drule CL_Semantics_exists_mem_truthVal >> disch_tac >>
     gen_tac >> first_x_assum (qspec_then `p` mp_tac) >> metis_tac []) >>
  PURE_ASM_REWRITE_TAC [] >> metis_tac []
QED
