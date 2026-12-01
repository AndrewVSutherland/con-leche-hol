Theory CL3_Semantics_Tower_TowerKit_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Verify_Denote CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_Semantics_WellDenoted CLT_SetTheory_Derive_Sigma CLT_SetTheory_Core CL_SetTheory_Derive_Sigma_1
  CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2 CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2
  CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6
  CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_Semantics_Interp_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality fields_tele_ok:
  !Fs L rho. CL_TeleS_ok (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs)
Proof
  Induct >> simp [CL_Semantics_teleOfFields_def, CL_TeleS_ok_nil, CL_TeleS_ok_cons]
QED

(* Lean: ConLeche.Semantics.projNV_wellDenoted_tower  Semantics_Tower_TowerKit.lean:1245 *)
Theorem CL_Semantics_projNV_wellDenoted_tower:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (i:num) (Fs:CL_Term_Term list) (rho:num -> 'V) (e:CL_Term_Term) (sigma:num -> 'V).
       CL_Semantics_WellDenoted L sigma e ==>
       L.Mem (CL_Semantics_interp L sigma e)
         (CL_SetTheory_Tower_towerSet L w (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs)) ==>
       CL_Semantics_FieldsBound L w rho Fs ==>
       i < LENGTH Fs ==>
       CL_Semantics_WellDenoted L sigma (CL_Verify_projNV i e))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >>
  qid_spec_tac `sigma` >> qid_spec_tac `e` >> qid_spec_tac `rho` >>
  qid_spec_tac `i` >> qid_spec_tac `Fs` >>
  Induct >> simp [] >>
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >> strip_tac >>
  fs [CL_Semantics_FieldsBound_def, CL_Semantics_teleOfFields_def,
      CL_SetTheory_Tower_towerSet_def] >>
  qabbrev_tac `A = CL_Semantics_interp L rho h` >>
  qabbrev_tac `B = \a. CL_SetTheory_Tower_towerSet L w (LENGTH Fs)
                         (CL_Semantics_teleOfFields L (CL_Semantics_cons a rho) Fs)` >>
  `!a. L.Mem a A ==> L.Mem (B a) (CL_SetTheory_univ L w)` by
    (simp [Abbr `B`] >> rpt strip_tac >>
     irule CL_Semantics_towerSet_univ_teleOfFields >> simp []) >>
  Cases_on `i` >> simp [CL_Verify_projNV_def] >-
    (simp [CL_Semantics_WellDenoted_def] >>
     qexistsl_tac [`w`, `w`, `A`, `B`] >> simp [MAX_IDEM]) >>
  `CL_Semantics_WellDenoted L sigma (CL_Term_Term_snd e)` by
    (simp [CL_Semantics_WellDenoted_def] >>
     qexistsl_tac [`w`, `w`, `A`, `B`] >> simp [MAX_IDEM]) >>
  `?a b. L.Mem a A /\ L.Mem b (B a) /\
     (w = 0 ==> CL_Semantics_interp L sigma e = CL_SetTheory_pt L) /\
     (w <> 0 ==> CL_Semantics_interp L sigma e = CL_SetTheory_spair L a b)` by
    (irule CL_SetTheory_mem_sigma_elim >> simp []) >>
  `CL_Semantics_interp L sigma (CL_Term_Term_snd e) = b` by
    (simp [CL_Semantics_interp_snd] >> Cases_on `w = 0` >>
     fs [CL_SetTheory_ssnd_spair, CL_SetTheory_ssnd_pt] >>
     fs [Abbr `B`] >>
     metis_tac [CL_SetTheory_Tower_towerSet_zero_elim, fields_tele_ok]) >>
  rename1 `CL_Semantics_WellDenoted L sigma
             (CL_Verify_projNV j (CL_Term_Term_snd e))` >>
  qpat_x_assum `!ii rr ee ss. _`
    (qspecl_then [`j`, `CL_Semantics_cons a rho`, `CL_Term_Term_snd e`, `sigma`] mp_tac) >>
  fs [Abbr `B`]
QED
