Theory CL3_SetModel_TupleTower_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Sigma CLT_SetTheory_Core CL_SetTheory_Derive_Pt_2
  CLT_SetTheory_Derive_Pt CL_SetTheory_Derive_Univ_1 CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2
  CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4
  CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.Tower.towerSet_mem_univ  SetModel_TupleTower.lean:335 *)
Theorem CL_SetTheory_Tower_towerSet_mem_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (n:num) (TT:'V CL_SetTheory_Tower_TeleS).
       CL_TeleS_ok n TT ==>
       CL_SetTheory_Tower_BoundS L w n TT ==>
       L.Mem (CL_SetTheory_Tower_towerSet L w n TT) (CL_SetTheory_univ L w))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >>
  ho_match_mp_tac CL_TeleS_ok_ind >>
  simp [CL_SetTheory_Tower_towerSet_def, CL_SetTheory_Tower_BoundS_def,
        CL_SetTheory_unitSetAt_mem_univ] >>
  rpt strip_tac >>
  mp_tac (Q.SPEC `L` CL_SetTheory_sigma_mem_univ) >>
  simp [] >> disch_then (mp_tac o Q.SPECL [`w`, `w`, `A`,
    `\a. CL_SetTheory_Tower_towerSet L w n (B a)`]) >>
  simp [MAX_DEF]
QED

(* Lean: ConLeche.SetTheory.Tower.towerSet_zero_mem_univZero  SetModel_TupleTower.lean:347 *)
Theorem CL_SetTheory_Tower_towerSet_zero_mem_univZero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (TT:'V CL_SetTheory_Tower_TeleS).
       CL_TeleS_ok n TT ==> L.Mem (CL_SetTheory_Tower_towerSet L 0 n TT) (CL_SetTheory_univZero L))
Proof
  rpt gen_tac >> disch_tac >>
  ho_match_mp_tac CL_TeleS_ok_ind >> conj_tac
  >- (simp [CL_SetTheory_Tower_towerSet_def] >>
      drule_then (qspec_then `0` mp_tac) CL_SetTheory_unitSetAt_mem_univ >>
      simp [CL_SetTheory_univ_zero]) >>
  simp [CL_SetTheory_Tower_towerSet_def, CL_SetTheory_sigmaSet_zero,
        CL_SetTheory_truthVal_mem_univZero]
QED

(* Lean: ConLeche.SetTheory.Tower.towerSet_nil  SetModel_TupleTower.lean:360 *)
Theorem CL_SetTheory_Tower_towerSet_nil:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num). CL_SetTheory_Tower_towerSet L w 0 CL_SetTheory_Tower_TeleS_nil = CL_SetTheory_unitSetAt L w)
Proof
  simp [CL_SetTheory_Tower_towerSet_def]
QED
