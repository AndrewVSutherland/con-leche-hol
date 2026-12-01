Theory CL3_SetModel_TupleTower_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Sigma CLT_SetTheory_Core CLT_SetTheory_Derive_Empty
  CLT_SetModel_TupleTower CL_SetModel_TupleTower_1 CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2
  CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4
  CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.Tower.towerSet_elim  SetModel_TupleTower.lean:264 *)
Theorem CL_SetTheory_Tower_towerSet_elim:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(n:num) (TT:'V CL_SetTheory_Tower_TeleS).
          CL_TeleS_ok n TT ==>
          (!(x:'V).
             L.Mem x (CL_SetTheory_Tower_towerSet L w n TT) ==>
             CL_SetTheory_Tower_FitsS L n TT (CL_SetTheory_Tower_projList L n x) /\
             x = CL_SetTheory_Tower_mkTower L (CL_SetTheory_Tower_projList L n x))))
Proof
  gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  ho_match_mp_tac CL_TeleS_ok_ind >>
  simp [CL_SetTheory_Tower_towerSet_def, CL_SetTheory_Tower_projList_def,
        CL_SetTheory_Tower_FitsS_def, CL_SetTheory_Tower_mkTower_def,
        CL_SetTheory_mem_unitSetAt_iff, CL_SetTheory_unitAt_pos] >>
  rpt strip_tac >>
  drule CL_SetTheory_mem_sigma_elim >> disch_then drule >>
  simp [] >> rpt strip_tac >>
  gvs [CL_SetTheory_sfst_spair, CL_SetTheory_ssnd_spair] >>
  res_tac >> simp [] >> AP_TERM_TAC >> first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.SetTheory.Tower.towerSet_zero_elim  SetModel_TupleTower.lean:287 *)
Theorem CL_SetTheory_Tower_towerSet_zero_elim:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (TT:'V CL_SetTheory_Tower_TeleS).
       CL_TeleS_ok n TT ==>
       (!(x:'V).
          L.Mem x (CL_SetTheory_Tower_towerSet L 0 n TT) ==>
          x = CL_SetTheory_pt L /\ (?(ass:'V list). CL_SetTheory_Tower_FitsS L n TT ass)))
Proof
  gen_tac >> disch_tac >>
  ho_match_mp_tac CL_TeleS_ok_ind >>
  simp [CL_SetTheory_Tower_towerSet_def, CL_SetTheory_mem_unitSetAt_iff,
        CL_SetTheory_unitAt_zero] >>
  conj_tac
  >- (qexists_tac `[]` >> simp [CL_SetTheory_Tower_FitsS_def]) >>
  rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  drule CL_SetTheory_mem_sigma_elim >> disch_then drule >>
  simp [] >> rpt strip_tac >> gvs [] >>
  res_tac >> qexists_tac `a::ass` >> simp [CL_SetTheory_Tower_FitsS_def]
QED

(* Lean: ConLeche.SetTheory.Tower.projS_mem  SetModel_TupleTower.lean:300 *)
Theorem CL_SetTheory_Tower_projS_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(n:num) (TT:'V CL_SetTheory_Tower_TeleS).
          CL_TeleS_ok n TT ==>
          (!(x:'V).
             L.Mem x (CL_SetTheory_Tower_towerSet L w n TT) ==>
             (!(i:num).
                i < n ==>
                L.Mem (CL_SetTheory_Tower_projS L i x)
                  (CL_SetTheory_Tower_teleNth L n TT i (CL_SetTheory_Tower_projList L i x))))))
Proof
  rpt strip_tac >>
  drule_all CL_SetTheory_Tower_towerSet_elim >> strip_tac >>
  drule_all CL_SetTheory_Tower_fitsS_mem_teleNth >>
  simp [CL_SetTheory_Tower_projList_get, CL_SetTheory_Tower_projList_take,
        LESS_IMP_LESS_OR_EQ]
QED

(* Lean: ConLeche.SetTheory.Tower.projS_mem_zero  SetModel_TupleTower.lean:311 *)
Theorem CL_SetTheory_Tower_projS_mem_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (TT:'V CL_SetTheory_Tower_TeleS).
       CL_TeleS_ok n TT ==>
       (!(x:'V).
          CL_SetTheory_Tower_PropS L n TT ==>
          L.Mem x (CL_SetTheory_Tower_towerSet L 0 n TT) ==>
          (!(i:num).
             i < n ==>
             L.Mem (CL_SetTheory_Tower_projS L i x)
               (CL_SetTheory_Tower_teleNth L n TT i (CL_SetTheory_Tower_projList L i x)))))
Proof
  rpt strip_tac >>
  drule_all CL_SetTheory_Tower_towerSet_zero_elim >> strip_tac >> gvs [] >>
  drule_all CL_SetTheory_Tower_fitsS_replicate_of_prop >> strip_tac >>
  drule_all CL_SetTheory_Tower_fitsS_mem_teleNth >>
  simp [CL_SetTheory_Tower_projS_pt, CL_SetTheory_Tower_projList_pt, EL_REPLICATE] >>
  simp [REPLICATE_GENLIST, TAKE_GENLIST, MIN_DEF]
QED
