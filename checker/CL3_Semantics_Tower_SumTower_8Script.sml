Theory CL3_Semantics_Tower_SumTower_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CLT_Term_Syntax CLT_SetTheory_Derive_Omega CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted CLT_SetTheory_Core CL3_SetModel_TaggedSum_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.case_fibre_at  Semantics_Tower_SumTower.lean:609 *)
Theorem CL_Semantics_case_fibre_at:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (rhop:num -> 'V) (sigma:num -> 'V) (d:num).
       CL_Semantics_shiftE d 0 sigma = rhop ==>
       (!(Fss:CL_Term_Term list list).
          CL_Semantics_SumFieldsOkB L w rhop Fss ==>
          (!(k:'V).
             L.Mem k (CL_SetTheory_omega L) ==>
             CL_Semantics_interp L (CL_Semantics_cons k sigma)
               (CL_Semantics_caseAVAt w (MAP (CL_Semantics_towerBodyAV w) Fss) (d + 1) (CL_Term_Term_bvar 0)) =
               CL_SetTheory_Tower_natFibre L (CL_Semantics_sumFibre L w rhop Fss) k /\
             L.Mem
               (CL_Semantics_interp L (CL_Semantics_cons k sigma)
                  (CL_Semantics_caseAVAt w (MAP (CL_Semantics_towerBodyAV w) Fss) (d + 1)
                     (CL_Term_Term_bvar 0)))
               (CL_SetTheory_univ L w) /\
             CL_Semantics_WellDenoted L (CL_Semantics_cons k sigma)
               (CL_Semantics_caseAVAt w (MAP (CL_Semantics_towerBodyAV w) Fss) (d + 1) (CL_Term_Term_bvar 0)))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qspecl_then [`w`, `rhop`, `Fss`] mp_tac
    (UNDISCH (Q.SPEC `L` CL_Semantics_towers_facts)) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  qspecl_then [`w`, `MAP (CL_Semantics_towerBodyAV w) Fss`, `d + 1`,
               `CL_Term_Term_bvar 0`, `CL_Semantics_cons k sigma`] mp_tac
    (UNDISCH (Q.SPEC `L` CL_Semantics_caseAVAt_facts)) >>
  simp [CL_Semantics_shiftE_succ_cons, CL_Semantics_interp_def,
        CL_Semantics_WellDenoted_def, CL_Semantics_cons_def] >>
  strip_tac >>
  qspecl_then [`CL_Semantics_sumFibre L w rhop Fss`, `k`] mp_tac
    (UNDISCH (Q.SPEC `L` CL_SetTheory_Tower_natFibre_of_mem)) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  qspecl_then [`w`, `rhop`, `Fss`] mp_tac
    (UNDISCH (Q.SPEC `L` CL_Semantics_selFibre_towers)) >>
  impl_tac
  >- (qspecl_then [`w`, `rhop`, `Fss`] mp_tac
        (UNDISCH (Q.SPEC `L` CL_Semantics_SumFieldsOkB_bound)) >>
      asm_rewrite_tac []) >>
  disch_tac >> metis_tac []
QED

(* Lean: ConLeche.Semantics.case_fibre  Semantics_Tower_SumTower.lean:628 *)
Theorem CL_Semantics_case_fibre:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (rho:num -> 'V) (Fss:CL_Term_Term list list).
       CL_Semantics_SumFieldsOkB L w rho Fss ==>
       (!(k:'V).
          L.Mem k (CL_SetTheory_omega L) ==>
          CL_Semantics_interp L (CL_Semantics_cons k rho)
            (CL_Semantics_caseAVAt w (MAP (CL_Semantics_towerBodyAV w) Fss) 1 (CL_Term_Term_bvar 0)) =
            CL_SetTheory_Tower_natFibre L (CL_Semantics_sumFibre L w rho Fss) k /\
          L.Mem
            (CL_Semantics_interp L (CL_Semantics_cons k rho)
               (CL_Semantics_caseAVAt w (MAP (CL_Semantics_towerBodyAV w) Fss) 1 (CL_Term_Term_bvar 0)))
            (CL_SetTheory_univ L w) /\
          CL_Semantics_WellDenoted L (CL_Semantics_cons k rho)
            (CL_Semantics_caseAVAt w (MAP (CL_Semantics_towerBodyAV w) Fss) 1 (CL_Term_Term_bvar 0))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qspecl_then [`w`, `rho`, `rho`, `0`] mp_tac
    (UNDISCH (Q.SPEC `L` CL_Semantics_case_fibre_at)) >>
  simp [CL_Semantics_shiftE_zero_zero]
QED
