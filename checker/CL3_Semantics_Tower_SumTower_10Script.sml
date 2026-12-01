Theory CL3_Semantics_Tower_SumTower_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_SetTheory_Derive_Pt_2 CLT_Term_Syntax CLT_SetTheory_Derive_Omega CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted CL_SetModel_Ops_1 CLT_SetTheory_Derive_Sigma
  CLT_SetTheory_Core CLT_SetModel_Value CLT_SetModel_Ops CLT_SetTheory_Derive_Pt CL_Semantics_Interp_1 CL3_SetModel_TaggedSum_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetTheory_Derive_Sigma_1
  CL3_SetTheory_Derive_Sigma_2 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.sqSumBodyAV_interp  Semantics_Tower_SumTower.lean:663 *)
Theorem CL_Semantics_sqSumBodyAV_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Fss:CL_Term_Term list list).
       CL_Semantics_SumFieldsOkB L 0 rho Fss ==>
       CL_Semantics_interp L rho (CL_Semantics_sqSumBodyAV Fss) =
         CL_SetTheory_Tower_sumSet L 0 (CL_Semantics_sumFibre L 0 rho Fss))
Proof
  rpt strip_tac >>
  simp [CL_Semantics_sqSumBodyAV_def, CL_SetTheory_Tower_sumSet_def,
        CL_Semantics_interp_negAV, CL_SetTheory_sigmaSet_zero,
        CL_Semantics_interp_pi] >>
  irule CL_SetTheory_truthVal_congr >> simp [] >>
  simp [CL_SetModel_piV_eq_zero, CL_SetTheory_truthVal_mem_univZero,
        CL_SetModel_piR_zero, CL_Semantics_exists_mem_truthVal] >>
  simp [CL_Semantics_natAV_def, CL_Semantics_interp_def, CL_SetModel_bval_def] >>
  ‘!k. L.Mem k (CL_SetTheory_omega L) ==>
       CL_Semantics_interp L (CL_Semantics_cons k rho)
         (CL_Semantics_caseAVAt 0 (MAP (CL_Semantics_towerBodyAV 0) Fss) 1
           (CL_Term_Term_bvar 0)) =
       CL_SetTheory_Tower_natFibre L (CL_Semantics_sumFibre L 0 rho Fss) k’
    by metis_tac [CL_Semantics_case_fibre] >>
  ‘!p. (!x. ~L.Mem x (CL_SetTheory_truthVal L p)) <=> ~p’
    by (gen_tac >> drule CL_Semantics_exists_mem_truthVal >>
        disch_then (qspec_then ‘p’ mp_tac) >> metis_tac []) >>
  simp [] >> metis_tac []
QED
