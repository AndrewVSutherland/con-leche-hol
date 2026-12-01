Theory CL3_Semantics_Tower_SumTower_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Omega CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CL_SetTheory_Derive_Univ_1
  CL_SetTheory_Derive_TypeU_1 CLT_SetModel_Value CLT_Semantics_WellDenoted CLT_SetTheory_Basic CLT_SetModel_Ops CLT_SetTheory_Core
  CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_SetModel_TaggedSum_1 CL3_SetTheory_Basic_1 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.sumFibreLam_eq  Semantics_Tower_SumTower.lean:684 *)
Theorem CL_Semantics_sumFibreLam_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (rho:num -> 'V) (Fss:CL_Term_Term list list).
       CL_Semantics_SumFieldsOkB L w rho Fss ==>
       CL_Semantics_interp L rho
         (CL_Term_Term_lam CL_Semantics_natAV
            (CL_Semantics_caseAVAt w (MAP (CL_Semantics_towerBodyAV w) Fss) 1 (CL_Term_Term_bvar 0))) =
         CL_SetModel_lamR L (w + 1) (CL_SetTheory_omega L)
           (\(k:'V).
              CL_Semantics_interp L (CL_Semantics_cons k rho)
                (CL_Semantics_caseAVAt w (MAP (CL_Semantics_towerBodyAV w) Fss) 1 (CL_Term_Term_bvar 0))))
Proof
  rpt strip_tac >>
  simp [Once CL_Semantics_interp_def, CL_Semantics_natAV_def,
        CL_Semantics_interp_def, CL_SetModel_bval_def] >>
  `L.Mem (CL_SetTheory_natzero L) (CL_SetTheory_omega L)` by
    metis_tac [CL_SetTheory_natzero_mem] >>
  `L.Mem
     (CL_Semantics_interp L (CL_Semantics_cons (CL_SetTheory_natzero L) rho)
        (CL_Semantics_caseAVAt w (MAP (CL_Semantics_towerBodyAV w) Fss) 1
           (CL_Term_Term_bvar 0))) (CL_SetTheory_univ L w)` by
    metis_tac [CL_Semantics_case_fibre] >>
  qmatch_goalsub_abbrev_tac `CL_SetModel_lamR L (w + 1) (CL_SetTheory_omega L) FF` >>
  qpat_assum `CL_SetTheory L` (fn th => mp_tac
    (Q.SPECL [`CL_SetTheory_omega L`, `FF`, `CL_SetTheory_natzero L`]
      (SIMP_RULE (srw_ss ()) []
        (Q.SPEC `w + 1` (MATCH_MP CL_SetModel_lamV_eq_pos th))))) >>
  simp [Abbr `FF`] >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ, CL_SetTheory_IsTy_ne_pt]
QED
