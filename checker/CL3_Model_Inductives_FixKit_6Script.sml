Theory CL3_Model_Inductives_FixKit_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetModel_TupleTower
  CL_SetTheory_Derive_Empty_1 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_SetModel_TaggedSum_1 CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2
  CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6
  CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2
  CL3_Model_Inductives_FixKit_3 CL3_Model_Inductives_FixKit_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem fixFibre_head[local]:
  CL_SetTheory L /\
  L.Mem a (CL_Semantics_sumFibre L w rho [Fs] j) ==>
  j = 0 /\ L.Mem a (CL_SetTheory_Tower_towerSet L w (LENGTH Fs)
                        (CL_Semantics_teleOfFields L rho Fs))
Proof
  strip_tac >> Cases_on `j`
  >- (drule CL_Semantics_sumFibre_of_getElemQ >>
      disch_then (qspecl_then [`w`, `rho`, `[Fs]`, `0`, `Fs`] mp_tac) >>
      simp [oEL_def] >> metis_tac [])
  >> drule CL_Semantics_sumFibre_of_ge >>
     disch_then (qspecl_then [`w`, `rho`, `[Fs]`, `SUC n`] mp_tac) >>
     simp [] >> metis_tac [CL_SetTheory_not_mem_empty]
QED

(* Lean: ConLeche.Model.fixFibre_elim  Model_Inductives_FixKit.lean:693 *)
Theorem CL_Model_fixFibre_elim:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(rho':num -> 'V) (Fs:CL_Term_Term list) (x:'V).
          L.Mem x
            (CL_SetTheory_Tower_sumSet L w (CL_Semantics_sumFibre L w rho' [Fs ++ [CL_Semantics_idxEqAV []]])) ==>
          (?(fs:'V list).
             x = CL_SetTheory_Tower_inj L 0 (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])) /\
             CL_Semantics_SpineFit L rho' Fs fs /\
             L.Mem (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L]))
               (CL_SetTheory_Tower_towerSet L w (LENGTH (Fs ++ [CL_Semantics_idxEqAV []]))
                  (CL_Semantics_teleOfFields L rho' (Fs ++ [CL_Semantics_idxEqAV []]))))))
Proof
  rpt strip_tac >>
  drule CL_SetTheory_Tower_sumSet_elim >>
  disch_then (qspec_then `w` mp_tac) >> simp [] >>
  disch_then (qspecl_then [`CL_Semantics_sumFibre L w rho' [Fs ++ [CL_Semantics_idxEqAV []]]`, `x`] mp_tac) >>
  simp [] >> strip_tac >>
  drule_all fixFibre_head >> strip_tac >>
  drule CL_Semantics_towerSet_elim_teleOfFields >>
  disch_then (qspec_then `w` mp_tac) >> simp [] >>
  disch_then (qspecl_then [`Fs ++ [CL_Semantics_idxEqAV []]`, `rho'`, `a`] mp_tac) >>
  simp [] >> strip_tac >>
  qpat_x_assum `CL_Semantics_SpineFit L rho' (Fs ++ [_]) _`
    (mp_tac o SIMP_RULE (srw_ss()) [UNDISCH (Q.SPEC `L` CL_Semantics_spineFit_append_idxEq)]) >>
  strip_tac >> qexists_tac `bs` >> fs []
QED

Theorem fixFibre_fields_ok[local]:
  !Fs rho. CL_TeleS_ok (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs)
Proof
  Induct >> simp [CL_Semantics_teleOfFields_def, CL_TeleS_ok_nil, CL_TeleS_ok_cons]
QED

(* Lean: ConLeche.Model.fixFibre_zero_elim  Model_Inductives_FixKit.lean:713 *)
Theorem CL_Model_fixFibre_zero_elim:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho':num -> 'V) (Fs:CL_Term_Term list) (x:'V).
       L.Mem x
         (CL_SetTheory_Tower_sumSet L 0 (CL_Semantics_sumFibre L 0 rho' [Fs ++ [CL_Semantics_idxEqAV []]])) ==>
       x = CL_SetTheory_pt L /\ (?(fs:'V list). CL_Semantics_SpineFit L rho' Fs fs))
Proof
  gen_tac >> strip_tac >> rpt gen_tac >> disch_tac >>
  drule CL_SetTheory_Tower_sumSet_zero_elim >>
  disch_then (qspecl_then [`CL_Semantics_sumFibre L 0 rho' [Fs ++ [CL_Semantics_idxEqAV []]]`, `x`] mp_tac) >>
  simp [] >> strip_tac >> asm_rewrite_tac [] >>
  drule_all fixFibre_head >> strip_tac >>
  drule CL_SetTheory_Tower_towerSet_zero_elim >>
  disch_then (qspecl_then [`LENGTH (Fs ++ [CL_Semantics_idxEqAV []])`,
    `CL_Semantics_teleOfFields L rho' (Fs ++ [CL_Semantics_idxEqAV []])`] mp_tac) >>
  SIMP_TAC bool_ss [fixFibre_fields_ok] >>
  disch_then (qspec_then `a` mp_tac) >> asm_rewrite_tac [] >> strip_tac >>
  qpat_x_assum `CL_SetTheory_Tower_FitsS L _ _ _`
    (mp_tac o SIMP_RULE bool_ss (map (UNDISCH o Q.SPEC `L`)
       [CL_Semantics_fitsS_teleOfFields, CL_Semantics_spineFit_append_idxEq])) >>
  metis_tac []
QED
