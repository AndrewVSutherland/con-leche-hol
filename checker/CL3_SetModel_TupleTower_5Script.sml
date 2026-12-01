Theory CL3_SetModel_TupleTower_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Core CLT_SetTheory_Derive_Pt CL_SetTheory_Derive_Pt_2 CLT_SetTheory_Derive_Sigma
  CLT_SetTheory_Derive_Empty CLT_SetModel_TupleTower CL_SetTheory_Derive_Pt_1 CL3_SetTheory_Derive_Sigma_1
  CL3_SetTheory_Derive_Sigma_2 CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3
  CL3_SetModel_TupleTower_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.Tower.fitsS_mem_teleNth  SetModel_TupleTower.lean:194 *)
Theorem CL_SetTheory_Tower_fitsS_mem_teleNth:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (TT:'V CL_SetTheory_Tower_TeleS).
       CL_TeleS_ok n TT ==>
       (!(ass:'V list).
          CL_SetTheory_Tower_FitsS L n TT ass ==>
          (!(i:num). i < n ==> L.Mem (EL i ass) (CL_SetTheory_Tower_teleNth L n TT i (TAKE i ass)))))
Proof
  gen_tac >> disch_tac >>
  ho_match_mp_tac CL_TeleS_ok_ind >> conj_tac
  >- simp []
  >> rpt gen_tac >> strip_tac >> gen_tac >> Cases_on `ass` >> simp [CL_SetTheory_Tower_FitsS_def] >> rpt strip_tac >> Cases_on `i` >>
  gvs [CL_SetTheory_Tower_FitsS_def, CL_SetTheory_Tower_teleNth_def, TAKE_def, EL] >>
  metis_tac []
QED

(* Lean: ConLeche.SetTheory.Tower.fitsS_replicate_of_prop  SetModel_TupleTower.lean:203 *)
Theorem CL_SetTheory_Tower_fitsS_replicate_of_prop:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (TT:'V CL_SetTheory_Tower_TeleS).
       CL_TeleS_ok n TT ==>
       (!(ass:'V list).
          CL_SetTheory_Tower_PropS L n TT ==>
          CL_SetTheory_Tower_FitsS L n TT ass ==>
          CL_SetTheory_Tower_FitsS L n TT (REPLICATE n (CL_SetTheory_pt L))))
Proof
  gen_tac >> disch_tac >>
  ho_match_mp_tac CL_TeleS_ok_ind >> conj_tac
  >- simp [CL_SetTheory_Tower_FitsS_def, REPLICATE]
  >> rpt gen_tac >> strip_tac >> gen_tac >> Cases_on `ass` >>
  simp [CL_SetTheory_Tower_PropS_def, CL_SetTheory_Tower_FitsS_def, REPLICATE] >> rpt strip_tac >>
  `h = CL_SetTheory_pt L` by metis_tac [CL_SetTheory_eq_pt_of_mem_univZero] >>
  gvs [] >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.Tower.mkTower_mem  SetModel_TupleTower.lean:215 *)
Theorem CL_SetTheory_Tower_mkTower_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(n:num) (TT:'V CL_SetTheory_Tower_TeleS).
          CL_TeleS_ok n TT ==>
          (!(ass:'V list).
             CL_SetTheory_Tower_FitsS L n TT ass ==>
             L.Mem (CL_SetTheory_Tower_mkTower L ass) (CL_SetTheory_Tower_towerSet L w n TT))))
Proof
  gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  ho_match_mp_tac CL_TeleS_ok_ind >> conj_tac
  >- (gen_tac >> Cases_on `ass` >>
      simp [CL_SetTheory_Tower_FitsS_def, CL_SetTheory_Tower_mkTower_def,
            CL_SetTheory_Tower_towerSet_def] >>
      metis_tac [CL_SetTheory_unitAt_pos, CL_SetTheory_unitAt_mem_unitSetAt])
  >> rpt gen_tac >> strip_tac >> gen_tac >> Cases_on `ass` >>
  simp [CL_SetTheory_Tower_FitsS_def, CL_SetTheory_Tower_mkTower_def,
        CL_SetTheory_Tower_towerSet_def] >> strip_tac >>
  irule CL_SetTheory_spair_mem >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.Tower.pt_mem_tower  SetModel_TupleTower.lean:226 *)
Theorem CL_SetTheory_Tower_pt_mem_tower:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (TT:'V CL_SetTheory_Tower_TeleS).
       CL_TeleS_ok n TT ==>
       (!(ass:'V list).
          CL_SetTheory_Tower_FitsS L n TT ass ==>
          L.Mem (CL_SetTheory_pt L) (CL_SetTheory_Tower_towerSet L 0 n TT)))
Proof
  gen_tac >> disch_tac >>
  ho_match_mp_tac CL_TeleS_ok_ind >> conj_tac
  >- simp [CL_SetTheory_Tower_towerSet_def, CL_SetTheory_unitSetAt_zero,
           CL_SetTheory_pt_mem_unitSet]
  >> rpt gen_tac >> strip_tac >> gen_tac >> Cases_on `ass` >>
  simp [CL_SetTheory_Tower_FitsS_def, CL_SetTheory_Tower_towerSet_def] >> strip_tac >>
  irule CL_SetTheory_pt_mem_sigma >> simp [] >>
  qexists_tac `h` >> simp [] >>
  qexists_tac `CL_SetTheory_pt L` >> simp [] >> metis_tac []
QED
