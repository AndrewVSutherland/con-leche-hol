Theory CL3_Semantics_Inductives_TeleAcc_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Core CLT_SetTheory_Derive_Pair CL_SetTheory_Derive_Pt_1
  CLT_SetTheory_Derive_Pt CL_SetTheory_Derive_Universe_1 CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Empty
  CL_SetTheory_Derive_Tg_1 CLT_SetTheory_Derive_Tg CL_SetTheory_Derive_Empty_1
  CL3_Semantics_Inductives_HoleAcc_1 CL3_Semantics_Inductives_HoleAcc_2 CL3_Semantics_Inductives_HoleAcc_3
  CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2 CL3_SetTheory_Derive_Sigma_1
  CL3_SetTheory_Derive_Sigma_2 CL3_SetTheory_Derive_Pair_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Inductives_TeleAcc_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.TeleAccP  Semantics_Inductives_TeleAcc.lean:231 *)
Definition CL_Semantics_TeleAccP_def:
  ((CL_Semantics_TeleAccP : 'V CL_SetTheory_ops -> num -> (num -> (num -> 'V) -> 'V) -> num -> (num -> num -> bool) -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (w:num)
     (Af:num -> (num -> 'V) -> 'V)
     _
     _
     _
     [] <=>
     T) /\
  ((CL_Semantics_TeleAccP : 'V CL_SetTheory_ops -> num -> (num -> (num -> 'V) -> 'V) -> num -> (num -> num -> bool) -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (w:num)
     (Af:num -> (num -> 'V) -> 'V)
     (l:num)
     (Q:num -> num -> bool)
     (R:(num -> 'V) -> (num -> 'V) -> bool)
     ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list)) <=>
     CL_Semantics_AccOn L w Q R (Af l) FF /\
     CL_Semantics_SizeOn L w R (Af l) /\
     (!(rho:num -> 'V) (rho0:num -> 'V).
        R rho rho0 ==> CL_Semantics_SmallAt L w (CL_Semantics_interp L rho FF)) /\
     CL_Semantics_TeleAccP L w Af (l + 1) (CL_Semantics_shiftQ Q) (CL_Semantics_FrameRel_underBoth L R FF)
       Fs)
End

Theorem tele_support_tag_cases[local]:
  CL_SetTheory L ==>
  (L.Mem p (CL_Semantics_tagU L X Y) <=>
   (?b. L.Mem b X /\ p = CL_SetTheory_kpair L (CL_SetTheory_empty L) b) \/
   (?b. L.Mem b Y /\ p = CL_SetTheory_kpair L (CL_SetTheory_unitSet L) b))
Proof
  strip_tac >> simp [CL_Semantics_tagU_def, CL_SetTheory_mem_binUnion] >>
  fs [CL_SetTheory_def]
QED

Theorem tele_support_small[local]:
  CL_SetTheory L /\ CL_Semantics_SmallAt L w x /\ L.Mem a x ==>
  CL_Semantics_SmallAt L w a
Proof
  rw [CL_Semantics_SmallAt_def] >>
  drule CL_SetTheory_tg_isTGUniverse >>
  disch_then (qspec_then `w` mp_tac) >> simp [CL_IsTGUniverse_def] >>
  metis_tac []
QED

Theorem tele_support_down[local]:
  CL_Semantics_Adm (CL_Semantics_shiftQ Q) oo ==>
  FST oo <> 0 /\ CL_Semantics_Adm Q (CL_Semantics_Occ_down oo)
Proof
  Cases_on `oo` >> Cases_on `q` >>
  simp [CL_Semantics_Adm_def, CL_Semantics_shiftQ_def, CL_Semantics_Occ_down_def]
QED

Theorem tele_support_union_image[local]:
  CL_SetTheory L /\ L.Mem a A /\ L.Mem b (f a) ==>
  L.Mem b (L.sUnion (L.image f A))
Proof
  simp [CL_SetTheory_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.teleBound_support  Semantics_Inductives_TeleAcc.lean:240 *)
Theorem CL_Semantics_teleBound_support:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (ord:num -> bool) (Af:num -> (num -> 'V) -> 'V).
       (!(l:num) (tau:num -> 'V) (tau':num -> 'V).
          CL_Semantics_TAgr k ord l tau tau' ==> Af l tau = Af l tau') ==>
       (!(Fs:CL_Term_Term list) (l:num) (Q:num -> num -> bool) (R:(num -> 'V) -> (num -> 'V) -> bool).
          (!(i:num) (FF:CL_Term_Term).
             oEL i Fs = SOME FF ==>
             ord (l + i) ==>
             (!(tau:num -> 'V) (tau':num -> 'V).
                CL_Semantics_TAgr k ord (l + i) tau tau' ==>
                CL_Semantics_interp L tau FF = CL_Semantics_interp L tau' FF)) ==>
          CL_Semantics_TeleAccP L w Af l Q R Fs ==>
          (!(tau:num -> 'V).
             R tau tau ==>
             (!(fs:'V list).
                CL_Semantics_SpineFit L tau Fs fs ==>
                (?(B:'V) (g:'V -> num # ('V list # 'V)).
                   CL_SetTheory_Subset L B (CL_Semantics_teleBound L w ord Af l Fs tau) /\
                   (!(b:'V). L.Mem b B ==> CL_Semantics_Adm Q (g b) /\ CL_Semantics_Holds L tau (g b)) /\
                   (!(tau':num -> 'V).
                      R tau tau' ==>
                      (!(b:'V). L.Mem b B ==> CL_Semantics_Holds L tau' (g b)) ==>
                      CL_Semantics_SpineFit L tau' Fs fs))))))
Proof
  gen_tac >> strip_tac >> rpt gen_tac >> disch_tac >> Induct_on `Fs`
  >- (rpt gen_tac >> disch_tac >> simp [CL_Semantics_TeleAccP_def] >>
      rpt gen_tac >> disch_tac >> Cases_on `fs` >>
      simp [CL_Semantics_SpineFit_def, CL_SetTheory_empty_def] >>
      qexistsl_tac [`CL_SetTheory_empty L`, `\b. (0,[],CL_SetTheory_empty L)`] >>
      simp [CL_Semantics_teleBound_def, CL_SetTheory_Subset_def, CL_SetTheory_not_mem_empty]) >>
  rpt gen_tac >>
  rpt (disch_tac ORELSE gen_tac) >> Cases_on `fs` >>
  rename1 `FF::Fs` >>
  fs [CL_Semantics_TeleAccP_def, CL_Semantics_SpineFit_def] >>
  rename1 `L.Mem a (CL_Semantics_interp L tau FF)` >>
  rename1 `CL_Semantics_SpineFit L (CL_Semantics_cons a tau) Fs fs` >>
  `CL_Semantics_SmallAt L w (Af l tau)` by (fs [CL_Semantics_SizeOn_def] >> metis_tac []) >>
  `CL_Semantics_SmallAt L w (CL_Semantics_interp L tau FF)` by metis_tac [] >>
  `CL_Semantics_SmallAt L w a` by metis_tac [tele_support_small] >>
  qpat_x_assum `CL_Semantics_AccOn _ _ _ _ _ _` (mp_tac o REWRITE_RULE [CL_Semantics_AccOn_def]) >>
  disch_then (qspecl_then [`tau`, `tau`] mp_tac) >>
  simp [] >> disch_then (qspec_then `a` mp_tac) >> simp [] >>
  disch_then (qx_choose_then `B0` (qx_choose_then `g0` strip_assume_tac)) >>
  `!i FF'. oEL i Fs = SOME FF' ==> ord (i + (l + 1)) ==>
    !sig sig'. CL_Semantics_TAgr k ord (i + (l + 1)) sig sig' ==>
      CL_Semantics_interp L sig FF' = CL_Semantics_interp L sig' FF'` by
    (rpt gen_tac >>
     qpat_x_assum `!i t. oEL i (FF::Fs) = _ ==> _` (qspecl_then [`SUC i`, `FF'`] mp_tac) >>
     simp [oEL_def, ADD1, AC ADD_ASSOC ADD_COMM]) >>
  `!sig. R tau sig ==> L.Mem a (CL_Semantics_interp L sig FF) ==>
    CL_Semantics_FrameRel_underBoth L R FF (CL_Semantics_cons a tau) (CL_Semantics_cons a sig)` by
    (rw [CL_Semantics_FrameRel_underBoth_def] >> qexistsl_tac [`a`,`tau`,`sig`] >> simp []) >>
  qpat_x_assum `!l Q R. _ ==> CL_Semantics_TeleAccP _ _ _ _ _ _ _ ==> _`
    (qspecl_then [`l + 1`, `CL_Semantics_shiftQ Q`, `CL_Semantics_FrameRel_underBoth L R FF`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC ORELSE (simp [AC ADD_ASSOC ADD_COMM] >> metis_tac [])) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `CL_Semantics_cons a tau` mp_tac) >>
  impl_tac >- metis_tac [] >> disch_then (qspec_then `fs` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `B1` (qx_choose_then `g1` strip_assume_tac)) >>
  `!b. L.Mem b B1 ==> FST (g1 b) <> 0 /\ CL_Semantics_Adm Q (CL_Semantics_Occ_down (g1 b))` by
    metis_tac [tele_support_down] >>
  qexistsl_tac [`CL_Semantics_tagU L B0 B1`,
    `\p. if CL_SetTheory_sfst L p = CL_SetTheory_empty L then g0 (CL_SetTheory_ssnd L p)
         else CL_Semantics_Occ_down (g1 (CL_SetTheory_ssnd L p))`] >>
  rpt conj_tac
  >- (simp [CL_SetTheory_Subset_def, CL_Semantics_teleBound_def] >>
      rpt gen_tac >> disch_tac >>
      qpat_x_assum `L.Mem _ (CL_Semantics_tagU L B0 B1)` mp_tac >>
      simp [tele_support_tag_cases] >> strip_tac >> gvs [CL_SetTheory_Subset_def]
      >- (disj1_tac >> qexists_tac `b` >>
          simp [CL_Semantics_guardU_def] >> metis_tac []) >>
      disj2_tac >> qexists_tac `b` >> simp [CL_Semantics_guardU_def] >>
      Cases_on `ord l` >> simp []
      >- (irule tele_support_union_image >> simp [] >> qexists_tac `a` >> simp [] >> metis_tac []) >>
      `CL_Semantics_TAgr k ord (l + 1) (CL_Semantics_cons a tau)
         (CL_Semantics_cons (CL_SetTheory_empty L) tau)` by
        (irule CL_Semantics_TAgr_cons_nonord >> simp [CL_Semantics_TAgr_def]) >>
      drule_then (qspecl_then [`w`,`k`,`ord`,`Af`] mp_tac) CL_Semantics_teleBound_agr >>
      simp [] >> disch_then (qspecl_then [`Fs`,`l+1`] mp_tac) >> simp [] >>
      disch_then (qspecl_then [`CL_Semantics_cons a tau`, `CL_Semantics_cons (CL_SetTheory_empty L) tau`] mp_tac) >>
      simp [] >> metis_tac [])
  >- (gen_tac >> disch_tac >>
      qpat_x_assum `L.Mem _ (CL_Semantics_tagU L B0 B1)` mp_tac >>
      simp [tele_support_tag_cases] >> strip_tac >>
      gvs [CL_SetTheory_sfst_kpair, CL_SetTheory_ssnd_kpair, CL_SetTheory_unitSet_ne_empty] >>
      rename1 `L.Mem b B1` >>
      `FST (g1 b) <> 0` by metis_tac [] >>
      `CL_Semantics_Holds L (CL_Semantics_cons a tau) (g1 b)` by metis_tac [] >>
      drule_then (qspecl_then [`a`,`tau`,`g1 b`] mp_tac) CL_Semantics_holds_cons_down >>
      simp []) >>
  rpt strip_tac >>
  rename1 `R tau tau'` >>
  `L.Mem a (CL_Semantics_interp L tau' FF)` by
    (qpat_x_assum `!rho'. R tau rho' ==> _ ==> L.Mem a _` (qspec_then `tau'` irule) >>
     simp [] >> rpt strip_tac >>
     qpat_x_assum `!p. L.Mem p (CL_Semantics_tagU L B0 B1) ==> _`
       (qspec_then `CL_SetTheory_kpair L (CL_SetTheory_empty L) b` mp_tac) >>
     simp [CL_Semantics_kpair_empty_mem_tagU, CL_SetTheory_sfst_kpair, CL_SetTheory_ssnd_kpair]) >>
  simp [] >>
  qpat_x_assum `!rho'. CL_Semantics_FrameRel_underBoth _ _ _ _ rho' ==> _`
    (qspec_then `CL_Semantics_cons a tau'` mp_tac) >>
  impl_tac >-
    (qpat_x_assum `!sig. R tau sig ==> _ ==> CL_Semantics_FrameRel_underBoth _ _ _ _ _`
       (qspec_then `tau'` mp_tac) >> simp []) >>
  impl_tac >- (
    rpt strip_tac >>
    `FST (g1 b) <> 0` by metis_tac [] >>
    `CL_Semantics_Holds L tau' (CL_Semantics_Occ_down (g1 b))` by
      (qpat_x_assum `!p. L.Mem p (CL_Semantics_tagU L B0 B1) ==> _`
         (qspec_then `CL_SetTheory_kpair L (CL_SetTheory_unitSet L) b` mp_tac) >>
       simp [CL_Semantics_kpair_unit_mem_tagU, CL_SetTheory_sfst_kpair,
             CL_SetTheory_ssnd_kpair, CL_SetTheory_unitSet_ne_empty]) >>
    drule_then (qspecl_then [`a`,`tau'`,`g1 b`] mp_tac) CL_Semantics_holds_cons_down >>
    simp []) >>
  simp []
QED
