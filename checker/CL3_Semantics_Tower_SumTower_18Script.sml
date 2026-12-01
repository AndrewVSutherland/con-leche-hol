Theory CL3_Semantics_Tower_SumTower_18
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CLT_Term_Syntax CLT_SetModel_Value CLT_SetTheory_Derive_Omega CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CL_SetTheory_Derive_Univ_1 CL_SetTheory_Derive_TypeU_1 CLT_Semantics_WellDenoted
  CL_Semantics_WellDenoted_1 CLT_SetTheory_Basic CLT_SetModel_Ops CLT_SetTheory_Core CL_SetModel_Ops_2
  CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Graphs CL_SetModel_Ops_1
  CLT_SetTheory_Derive_Sigma CL_SetTheory_Derive_Graphs_1 CL_SetModel_Ops_3 CLT_Term_Const
  CL3_SetTheory_Derive_Univ_1 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TaggedSum_1 CL3_SetTheory_Basic_1 CL3_SetModel_Value_1
  CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_SetTheory_Derive_Omega_1
  CL3_SetTheory_Derive_Omega_2 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.sumFibreLam_facts  Semantics_Tower_SumTower.lean:1289 *)
Theorem CL_Semantics_sumFibreLam_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (rhop:num -> 'V) (sigma:num -> 'V) (d:num).
       CL_Semantics_shiftE d 0 sigma = rhop ==>
       (!(Fss:CL_Term_Term list list).
          CL_Semantics_SumFieldsOkB L w rhop Fss ==>
          CL_Semantics_interp L sigma
            (CL_Term_Term_lam CL_Semantics_natAV
               (CL_Semantics_caseAVAt w (MAP (CL_Semantics_towerBodyAV w) Fss) (d + 1) (CL_Term_Term_bvar 0))) =
            CL_SetModel_lamR L (w + 1) (CL_SetTheory_omega L)
              (CL_SetTheory_Tower_natFibre L (CL_Semantics_sumFibre L w rhop Fss)) /\
          L.Mem
            (CL_SetModel_lamR L (w + 1) (CL_SetTheory_omega L)
               (CL_SetTheory_Tower_natFibre L (CL_Semantics_sumFibre L w rhop Fss)))
            (CL_SetModel_psigmaFibreSpace L w (CL_SetTheory_omega L)) /\
          CL_Semantics_WellDenoted L sigma
            (CL_Term_Term_lam CL_Semantics_natAV
               (CL_Semantics_caseAVAt w (MAP (CL_Semantics_towerBodyAV w) Fss) (d + 1) (CL_Term_Term_bvar 0)))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  qspecl_then [`w`, `rhop`, `sigma`, `d`] mp_tac
    (MP (Q.SPEC `L` CL_Semantics_case_fibre_at) (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  simp [] >> disch_then (qspec_then `Fss` mp_tac) >> simp [] >>
  qabbrev_tac `body = CL_Semantics_caseAVAt w (MAP (CL_Semantics_towerBodyAV w) Fss)
    (d + 1) (CL_Term_Term_bvar 0)` >>
  qabbrev_tac `fib = CL_SetTheory_Tower_natFibre L (CL_Semantics_sumFibre L w rhop Fss)` >>
  strip_tac >>
  `L.Mem (CL_SetTheory_natzero L) (CL_SetTheory_omega L)` by simp [CL_SetTheory_natzero_mem] >>
  `!k. L.Mem k (CL_SetTheory_omega L) ==> L.Mem (fib k) (CL_SetTheory_univ L w)` by metis_tac [] >>
  `fib (CL_SetTheory_natzero L) <> CL_SetTheory_pt L` by
    metis_tac [CL_SetTheory_IsTy_of_mem_univ, CL_SetTheory_IsTy_ne_pt] >>
  `CL_Semantics_interp L sigma CL_Semantics_natAV = CL_SetTheory_omega L` by
    simp [CL_Semantics_natAV_def, CL_Semantics_interp_def, CL_SetModel_bval_def] >>
  simp [CL_Semantics_WellDenoted_lam, CL_Semantics_interp_def, CL_SetTheory_IsTy_omega] >>
  conj_tac >- (
    `CL_SetModel_lamV L (CL_SetTheory_omega L)
      (\k. CL_Semantics_interp L (CL_Semantics_cons k sigma) body) =
     CL_SetModel_lamV L (CL_SetTheory_omega L) fib` by
       (irule CL_SetModel_lamV_congr >> simp [] >> metis_tac []) >>
    pop_assum SUBST1_TAC >> irule CL_SetModel_lamV_eq_pos >> simp [] >> metis_tac []) >>
  conj_tac >- (irule (Q.SPECL [`w`, `CL_SetTheory_omega L`, `CL_SetTheory_natzero L`, `fib`]
    (MP (Q.SPEC `L` CL_SetModel_lamR_mem_psigmaFibreSpace) (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >> simp []) >>
  simp [CL_Semantics_natAV_def, CL_Semantics_WellDenoted_def] >> metis_tac []
QED

Theorem sumTower_inj_head_interp:
  CL_Semantics_interp L sigma (CL_Term_Term_const CL_Term_BConst_psigmaMk [w;w]) =
  CL_SetModel_psigmaMkV L w w
Proof
  simp [CL_Semantics_interp_def, CL_SetModel_bval_def, CL_Term_lv_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_THM]
QED

Theorem sumTower_nat_interp:
  CL_Semantics_interp L sigma CL_Semantics_natAV = CL_SetTheory_omega L
Proof
  simp [CL_Semantics_interp_def, CL_Semantics_natAV_def, CL_SetModel_bval_def]
QED

Theorem sumTower_fibre_at_vnat:
  CL_SetTheory L ==>
  CL_SetTheory_app L
    (CL_SetModel_lamR L (w + 1) (CL_SetTheory_omega L) (CL_SetTheory_Tower_natFibre L f))
    (CL_SetTheory_vnat L i) = f i
Proof
  simp [CL_SetModel_app_lamR_pos, CL_SetTheory_vnat_mem_omega, CL_SetTheory_Tower_natFibre_vnat]
QED

(* Lean: ConLeche.Semantics.sumInjAtAV_interp  Semantics_Tower_SumTower.lean:1308 *)
Theorem CL_Semantics_sumInjAtAV_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (rhop:num -> 'V) (sigma:num -> 'V) (d:num).
       CL_Semantics_shiftE d 0 sigma = rhop ==>
       (!(Fss:CL_Term_Term list list).
          CL_Semantics_SumFieldsOkB L w rhop Fss ==>
          (!(tag:CL_Term_Term) (payload:CL_Term_Term) (i:num).
             CL_Semantics_interp L sigma tag = CL_SetTheory_vnat L i ==>
             (w <> 0 ==> L.Mem (CL_Semantics_interp L sigma payload) (CL_Semantics_sumFibre L w rhop Fss i)) ==>
             CL_Semantics_interp L sigma (CL_Semantics_sumInjAtAV w Fss d tag payload) =
               CL_Semantics_injW L w i (CL_Semantics_interp L sigma payload))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  qspecl_then [`w`, `rhop`, `sigma`, `d`] mp_tac
    (MP (Q.SPEC `L` CL_Semantics_sumFibreLam_facts) (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  simp [] >> disch_then (qspec_then `Fss` mp_tac) >> simp [] >> strip_tac >>
  qabbrev_tac `BB = CL_SetModel_lamR L (w + 1) (CL_SetTheory_omega L)
    (CL_SetTheory_Tower_natFibre L (CL_Semantics_sumFibre L w rhop Fss))` >>
  simp [CL_Semantics_sumInjAtAV_def, CL_Term_Term_mkAppN_def, CL_Semantics_interp_app,
        sumTower_inj_head_interp, sumTower_nat_interp] >>
  Cases_on `w = 0` >-
    gvs [CL_SetModel_psigmaMkV_eq_pt, CL_SetTheory_app_pt, CL_Semantics_injW_zero] >>
  `L.Mem (CL_Semantics_interp L sigma payload) (CL_SetTheory_app L BB (CL_SetTheory_vnat L i))` by
    simp [Abbr `BB`, sumTower_fibre_at_vnat] >>
  simp [CL_SetModel_psigmaMkV_app, CL_Semantics_omega_mem_univ_pos, CL_SetTheory_vnat_mem_omega,
        CL_Semantics_injW_pos, CL_SetTheory_Tower_inj_def, MAX_IDEM]
QED

Theorem sumTower_pi_slot:
  !L A f a B. CL_SetTheory L /\
  L.Mem f (CL_SetModel_piV L A B) /\ L.Mem a A ==>
  L.Mem (CL_SetTheory_app L f a) (B a) /\
  (CL_SetTheory_IsTy L A ==> CL_SetModel_AppliesTo L f a)
Proof
  metis_tac [CL_SetModel_app_mem_piV, CL_SetModel_appliesTo_of_mem_piV]
QED

fun sumTower_take_slot mp ap =
  qpat_assum `CL_SetTheory L` (fn hL =>
  qpat_assum mp (fn hm =>
  qpat_assum ap (fn ha =>
    strip_assume_tac (BETA_RULE (MATCH_MP sumTower_pi_slot (CONJ hL (CONJ hm ha)))))));

(* Lean: ConLeche.Semantics.sumInjAtAV_wellDenoted  Semantics_Tower_SumTower.lean:1334 *)
Theorem CL_Semantics_sumInjAtAV_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (rhop:num -> 'V) (sigma:num -> 'V) (d:num).
       CL_Semantics_shiftE d 0 sigma = rhop ==>
       (!(Fss:CL_Term_Term list list).
          CL_Semantics_SumFieldsOkB L w rhop Fss ==>
          (!(tag:CL_Term_Term) (payload:CL_Term_Term) (i:num).
             CL_Semantics_WellDenoted L sigma tag ==>
             CL_Semantics_interp L sigma tag = CL_SetTheory_vnat L i ==>
             CL_Semantics_WellDenoted L sigma payload ==>
             (w <> 0 ==> L.Mem (CL_Semantics_interp L sigma payload) (CL_Semantics_sumFibre L w rhop Fss i)) ==>
             CL_Semantics_WellDenoted L sigma (CL_Semantics_sumInjAtAV w Fss d tag payload))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> rpt strip_tac >>
  qspecl_then [`w`, `rhop`, `sigma`, `d`] mp_tac
    (MP (Q.SPEC `L` CL_Semantics_sumFibreLam_facts) (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  simp [] >> disch_then (qspec_then `Fss` mp_tac) >> simp [] >>
  qabbrev_tac `bt = CL_Term_Term_lam CL_Semantics_natAV
    (CL_Semantics_caseAVAt w (MAP (CL_Semantics_towerBodyAV w) Fss) (d + 1) (CL_Term_Term_bvar 0))` >>
  qabbrev_tac `BB = CL_SetModel_lamR L (w + 1) (CL_SetTheory_omega L)
    (CL_SetTheory_Tower_natFibre L (CL_Semantics_sumFibre L w rhop Fss))` >>
  strip_tac >>
  `CL_Semantics_WellDenoted L sigma CL_Semantics_natAV` by
    simp [CL_Semantics_natAV_def, CL_Semantics_WellDenoted_def] >>
  `CL_Semantics_WellDenoted L sigma (CL_Term_Term_const CL_Term_BConst_psigmaMk [w;w])` by
    simp [CL_Semantics_WellDenoted_def] >>
  PURE_REWRITE_TAC [CL_Semantics_sumInjAtAV_def] >>
  qpat_assum `Abbrev (bt = _)` (fn h => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] h)]) >>
  Cases_on `w = 0` >- (
    qpat_x_assum `w = 0` SUBST_ALL_TAC >>
    `CL_Semantics_interp L sigma (CL_Term_Term_const CL_Term_BConst_psigmaMk [0;0]) =
     CL_SetTheory_pt L` by simp [sumTower_inj_head_interp, CL_SetModel_psigmaMkV_eq_pt] >>
    qspecl_then [`[CL_Semantics_natAV; bt; tag; payload]`,
                 `CL_Term_Term_const CL_Term_BConst_psigmaMk [0;0]`, `sigma`] mp_tac
      (MP (Q.SPEC `L` CL_Semantics_mkAppN_wellDenoted_of_pt_head)
        (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
    simp [] >> metis_tac []
  ) >>
  `L.Mem (CL_SetTheory_omega L) (CL_SetTheory_univ L w)` by
    simp [CL_Semantics_omega_mem_univ_pos] >>
  `L.Mem (CL_SetTheory_vnat L i) (CL_SetTheory_omega L)` by simp [CL_SetTheory_vnat_mem_omega] >>
  `L.Mem (CL_Semantics_interp L sigma payload) (CL_SetTheory_app L BB (CL_SetTheory_vnat L i))` by
    simp [Abbr `BB`, sumTower_fibre_at_vnat] >>
  drule_then (qspec_then `w` assume_tac) CL_Semantics_psigmaMkV_ww_mem >>
  sumTower_take_slot `L.Mem (CL_SetModel_psigmaMkV L w w) _`
    `L.Mem (CL_SetTheory_omega L) (CL_SetTheory_univ L w)` >>
  sumTower_take_slot `L.Mem (CL_SetTheory_app L (CL_SetModel_psigmaMkV L w w) _) _`
    `L.Mem BB (CL_SetModel_psigmaFibreSpace L w (CL_SetTheory_omega L))` >>
  sumTower_take_slot `L.Mem (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_psigmaMkV L w w) _) BB) _`
    `L.Mem (CL_SetTheory_vnat L i) (CL_SetTheory_omega L)` >>
  sumTower_take_slot `L.Mem (CL_SetTheory_app L (CL_SetTheory_app L
     (CL_SetTheory_app L (CL_SetModel_psigmaMkV L w w) _) BB) (CL_SetTheory_vnat L i)) _`
    `L.Mem (CL_Semantics_interp L sigma payload) (CL_SetTheory_app L BB (CL_SetTheory_vnat L i))` >>
  qpat_assum `CL_SetTheory L` (fn hL =>
    qpat_assum `L.Mem BB (CL_SetModel_psigmaFibreSpace L w (CL_SetTheory_omega L))` (fn hB =>
    qpat_assum `L.Mem (CL_SetTheory_vnat L i) (CL_SetTheory_omega L)` (fn hi =>
      let val h = Q.SPECL [`w`, `CL_SetTheory_omega L`, `BB`, `CL_SetTheory_vnat L i`]
        (MP (Q.SPEC `L` CL_SetModel_psigmaFibre_apply) hL)
      in assume_tac (MATCH_MP (MATCH_MP CL_SetTheory_IsTy_of_mem_univ hL) (MP (MP h hB) hi)) end))) >>
  simp [
    CL_Term_Term_mkAppN_def, CL_Semantics_WellDenoted_app, CL_Semantics_interp_app,
    sumTower_inj_head_interp, sumTower_nat_interp, CL_SetTheory_IsTy_univ, CL_SetModel_IsTy_piV,
    CL_SetTheory_IsTy_omega, CL_SetModel_psigmaFibreSpace_def]
QED
