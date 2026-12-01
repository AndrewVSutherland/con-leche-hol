Theory CL3_Semantics_Tower_TowerKit_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_SetModel_Ops
  CLT_Term_Syntax CLT_Term_Const CL_SetModel_Ops_3 CLT_SetModel_Value CL_SetModel_Ops_2 CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_Semantics_WellDenoted CL_Semantics_WellDenoted_1
  CL_SetModel_Ops_1 CL_SetTheory_Derive_Univ_1 CLT_SetTheory_Core CL_Semantics_Interp_1
  CLT_SetTheory_Derive_TypeU CLT_Semantics_Tower_TowerKit CLT_SetModel_Tower CL_SetTheory_Derive_Empty_1
  CL_SetTheory_Derive_Pt_1 CLT_SetTheory_Derive_Pt CL_SetTheory_Derive_Pt_2 CL3_SetModel_TupleTower_1
  CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5
  CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9
  CL3_Semantics_BasisOk_1 CL3_Semantics_BasisOk_2 CL3_Semantics_BasisOk_3 CL3_SetModel_Tower_1
  CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.towerBodyAVPos_wellDenoted  Semantics_Tower_TowerKit.lean:471 *)
Theorem CL_Semantics_towerBodyAVPos_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(Fs:CL_Term_Term list) (rho:num -> 'V).
          CL_Semantics_FieldsOkB L w rho Fs ==>
          CL_Semantics_WellDenoted L rho (CL_Semantics_towerBodyAVPos w Fs)))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >> Induct_on `Fs` >>
  simp [CL_Semantics_towerBodyAVPos_def, CL_Semantics_WellDenoted_const] >>
  rpt gen_tac >> disch_tac >>
  `CL_Semantics_FieldsBound L w rho (h::Fs)` by metis_tac [CL_Semantics_FieldsOkB_toBound] >>
  fs [CL_Semantics_FieldsBound_def, CL_Semantics_FieldsOkB_def] >>
  simp [CL_Semantics_WellDenoted_app, CL_Semantics_WellDenoted_lam,
        CL_Semantics_WellDenoted_const, CL_Semantics_interp_def, CL_SetModel_bval_def, CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def] >>
  conj_tac
  >- (mp_tac (Q.SPECL [`L`, `w+1`, `CL_SetTheory_univ L w`, `CL_SetModel_psigmaV L w w`,
           `CL_Semantics_interp L rho h`,
           `\A. CL_SetModel_piR L (w+1) (CL_SetModel_psigmaFibreSpace L w A) (\x. CL_SetTheory_univ L w)`]
           CL_SetModel_appliesTo_of_mem_piR) >>
      simp [CL_Semantics_psigmaV_rr_mem, CL_SetTheory_IsTy_univ]) >>
  qabbrev_tac `A = CL_Semantics_interp L rho h` >>
  qabbrev_tac `B = \x. CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Semantics_towerBodyAVPos w Fs)` >>
  `L.Mem (CL_SetTheory_app L (CL_SetModel_psigmaV L w w) A)
    (CL_SetModel_piR L (w+1) (CL_SetModel_psigmaFibreSpace L w A) (\x. CL_SetTheory_univ L w))` by
    (mp_tac (Q.SPECL [`L`, `w+1`, `CL_SetTheory_univ L w`, `CL_SetModel_psigmaV L w w`, `A`,
           `\A. CL_SetModel_piR L (w+1) (CL_SetModel_psigmaFibreSpace L w A) (\x. CL_SetTheory_univ L w)`]
           CL_SetModel_app_mem_piR_pos) >> simp [CL_Semantics_psigmaV_rr_mem]) >>
  `L.Mem (CL_SetModel_lamV L A B) (CL_SetModel_psigmaFibreSpace L w A)` by
    (simp [CL_SetModel_psigmaFibreSpace_def] >> irule CL_SetModel_lamV_mem >>
     simp [CL_SetTheory_IsTy_univ, Abbr `B`] >>
     metis_tac [CL_Semantics_towerBodyAVPos_interp, CL_Semantics_towerSet_univ_teleOfFields]) >>
  metis_tac [CL_SetModel_appliesTo_of_mem_piR, CL_SetModel_IsTy_piR,
             CL_SetModel_psigmaFibreSpace_def, CL_SetModel_IsTy_piV]
QED

(* Lean: ConLeche.Semantics.towerBodyAV_wellDenoted  Semantics_Tower_TowerKit.lean:512 *)
Theorem CL_Semantics_towerBodyAV_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Fs:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_FieldsOkB L w rho Fs ==> CL_Semantics_WellDenoted L rho (CL_Semantics_towerBodyAV w Fs))
Proof
  rpt strip_tac >> Cases_on `w = 0` >>
  gvs [CL_Semantics_towerBodyAV_zero, CL_Semantics_towerBodyAV_pos] >>
  metis_tac [CL_Semantics_sqBodyAV_wellDenoted, CL_Semantics_towerBodyAVPos_wellDenoted]
QED

(* Lean: ConLeche.Semantics.towerEnds_mkPisAV  Semantics_Tower_TowerKit.lean:536 *)
Theorem CL_Semantics_towerEnds_mkPisAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ab:CL_Term_Term list) (rho:num -> 'V) (w:num).
       CL_SetModel_TowerEnds L (LENGTH ab)
         (CL_Semantics_interp L rho (CL_Semantics_mkPisAV ab (CL_Term_Term_sort w)))
         w)
Proof
  gen_tac >> strip_tac >> Induct >>
  simp [CL_Semantics_mkPisAV_def, CL_Semantics_interp_def, CL_SetModel_TowerEnds_def] >>
  rpt gen_tac >>
  qexistsl_tac [`CL_Semantics_interp L rho h`,
    `\x. CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Semantics_mkPisAV ab (CL_Term_Term_sort w))`] >>
  simp []
QED

(* Lean: ConLeche.Semantics.towerPath_of_spineFit  Semantics_Tower_TowerKit.lean:542 *)
Theorem CL_Semantics_towerPath_of_spineFit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (ab:CL_Term_Term list) (rho:num -> 'V) (vs:'V list).
       CL_Semantics_SpineFit L rho ab vs ==>
       CL_SetModel_TowerPath L (LENGTH ab)
         (CL_Semantics_interp L rho (CL_Semantics_mkPisAV ab (CL_Term_Term_sort w)))
         w)
Proof
  gen_tac >> strip_tac >> gen_tac >> Induct_on `ab` >>
  rpt gen_tac >> Cases_on `vs` >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_mkPisAV_def, CL_Semantics_interp_def,
        CL_SetModel_TowerPath_zero] >>
  strip_tac >> once_rewrite_tac [ADD1] >>
  irule CL_SetModel_TowerPath_succ >>
  simp [CL_Semantics_towerEnds_mkPisAV] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.univ_inj  Semantics_Tower_TowerKit.lean:551 *)
Theorem CL_Semantics_univ_inj:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(n:num) (m:num). CL_SetTheory_univ L n = CL_SetTheory_univ L m ==> n = m)
Proof
  gen_tac >> strip_tac >>
  `!a b. a < b ==> CL_SetTheory_univ L a <> CL_SetTheory_univ L b` by
     (rpt strip_tac >>
      `CL_SetTheory_Subset L (CL_SetTheory_univ L (a + 1)) (CL_SetTheory_univ L b)` by
        (irule CL_SetTheory_univ_mono >> simp []) >>
      metis_tac [CL_SetTheory_Subset_def, CL_SetTheory_univ_mem_univ, CL_SetTheory_not_mem_self]) >>
  metis_tac [LESS_LESS_CASES]
QED

Theorem TowerKit9_cons_eq[local]:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:CL_Term_Term) (A':CL_Term_Term) (ab:CL_Term_Term list) (ab':CL_Term_Term list) (rho:num -> 'V) (rho':num -> 'V) (n:num) (n':num).
       CL_Semantics_interp L rho (CL_Semantics_mkPisAV (A :: ab) (CL_Term_Term_sort n)) =
         CL_Semantics_interp L rho' (CL_Semantics_mkPisAV (A' :: ab') (CL_Term_Term_sort n')) ==>
       (!(vs:'V list).
          CL_Semantics_SpineFit L rho (A :: ab) vs ==>
          CL_Semantics_interp L rho A = CL_Semantics_interp L rho' A' /\
          (!(x:'V).
             L.Mem x (CL_Semantics_interp L rho A) ==>
             CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Semantics_mkPisAV ab (CL_Term_Term_sort n)) =
               CL_Semantics_interp L (CL_Semantics_cons x rho')
                 (CL_Semantics_mkPisAV ab' (CL_Term_Term_sort n')))))
Proof
  rpt strip_tac >>
  `CL_SetTheory_Strict L (CL_Semantics_interp L rho (CL_Semantics_mkPisAV (A::ab) (CL_Term_Term_sort n)))` by
    metis_tac [CL_SetModel_TowerPath_strict, CL_Semantics_towerPath_of_spineFit] >>
  fs [CL_Semantics_mkPisAV_def, CL_Semantics_interp_def] >>
  qabbrev_tac `D = CL_Semantics_interp L rho A` >>
  qabbrev_tac `D' = CL_Semantics_interp L rho' A'` >>
  qabbrev_tac `B = \x. CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Semantics_mkPisAV ab (CL_Term_Term_sort n))` >>
  qabbrev_tac `B' = \x. CL_Semantics_interp L (CL_Semantics_cons x rho') (CL_Semantics_mkPisAV ab' (CL_Term_Term_sort n'))` >>
  `!x. L.Mem x D ==> ?y. L.Mem y (B x)` by
    (simp [Abbr `B`] >> metis_tac [CL_SetModel_TowerEnds_nonempty, CL_Semantics_towerEnds_mkPisAV]) >>
  `!x. L.Mem x D' ==> ?y. L.Mem y (B' x)` by
    (simp [Abbr `B'`] >> metis_tac [CL_SetModel_TowerEnds_nonempty, CL_Semantics_towerEnds_mkPisAV]) >>
  `?y. L.Mem y (CL_SetModel_piV L D B)` by metis_tac [CL_SetModel_piV_nonempty] >>
  `CL_SetTheory_piSet L D B = CL_SetTheory_piSet L D' B'` by
    metis_tac [CL_SetModel_piV_eq_piSet_of] >>
  `!x. L.Mem x D ==> L.Mem x D' /\ B x = B' x` by metis_tac [CL_SetModel_piSet_inj] >>
  `!x. L.Mem x D' ==> L.Mem x D` by metis_tac [CL_SetModel_piSet_inj] >>
  `D = D'` by metis_tac [CL_SetTheory_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.spineFit_of_mkPisAV_eq  Semantics_Tower_TowerKit.lean:563 *)
Theorem CL_Semantics_spineFit_of_mkPisAV_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ab:CL_Term_Term list) (ab':CL_Term_Term list) (rho:num -> 'V) (rho':num -> 'V) (vs:'V list) (n:num) (n':num).
       LENGTH ab = LENGTH ab' ==>
       CL_Semantics_interp L rho (CL_Semantics_mkPisAV ab (CL_Term_Term_sort n)) =
         CL_Semantics_interp L rho' (CL_Semantics_mkPisAV ab' (CL_Term_Term_sort n')) ==>
       CL_Semantics_SpineFit L rho ab vs ==>
       CL_Semantics_SpineFit L rho' ab' vs /\ n = n')
Proof
  gen_tac >> strip_tac >> Induct_on `ab` >>
  rpt gen_tac >> Cases_on `ab'` >> Cases_on `vs` >>
  simp [CL_Semantics_SpineFit_def]
  >- (simp [CL_Semantics_mkPisAV_def, CL_Semantics_interp_def] >> metis_tac [CL_Semantics_univ_inj]) >>
  rpt strip_tac >>
  rename1 `CL_Semantics_SpineFit L (CL_Semantics_cons v rho) ab vs` >>
  rename1 `L.Mem v (CL_Semantics_interp L rho A)` >>
  `CL_Semantics_SpineFit L rho (A::ab) (v::vs)` by simp [CL_Semantics_SpineFit_def] >>
  imp_res_tac TowerKit9_cons_eq >> metis_tac []
QED

(* Lean: ConLeche.Semantics.spineFit_iff_of_mkPisAV_eq  Semantics_Tower_TowerKit.lean:597 *)
Theorem CL_Semantics_spineFit_iff_of_mkPisAV_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ab:CL_Term_Term list) (ab':CL_Term_Term list) (rho:num -> 'V) (rho':num -> 'V) (n:num) (n':num).
       LENGTH ab = LENGTH ab' ==>
       CL_Semantics_interp L rho (CL_Semantics_mkPisAV ab (CL_Term_Term_sort n)) =
         CL_Semantics_interp L rho' (CL_Semantics_mkPisAV ab' (CL_Term_Term_sort n')) ==>
       (!(vs:'V list).
          (CL_Semantics_SpineFit L rho ab vs <=> CL_Semantics_SpineFit L rho' ab' vs) /\
          (CL_Semantics_SpineFit L rho ab vs ==> n = n')))
Proof
  metis_tac [CL_Semantics_spineFit_of_mkPisAV_eq]
QED

(* Lean: ConLeche.Semantics.mkPisAV_sort_eq_unitSet  Semantics_Tower_TowerKit.lean:607 *)
Theorem CL_Semantics_mkPisAV_sort_eq_unitSet:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ab:CL_Term_Term list) (rho:num -> 'V) (n:num).
       (!(vs:'V list). ~CL_Semantics_SpineFit L rho ab vs) ==>
       CL_Semantics_interp L rho (CL_Semantics_mkPisAV ab (CL_Term_Term_sort n)) = CL_SetTheory_unitSet L)
Proof
  gen_tac >> strip_tac >> Induct_on `ab` >>
  simp [CL_Semantics_mkPisAV_def, CL_Semantics_interp_def] >>
  rpt gen_tac >> strip_tac
  >- (first_x_assum (qspec_then `[]` mp_tac) >> simp [CL_Semantics_SpineFit_def]) >>
  qabbrev_tac `A = CL_Semantics_interp L rho h` >>
  qabbrev_tac `B = \x. CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Semantics_mkPisAV ab (CL_Term_Term_sort n))` >>
  `!x. L.Mem x A ==> B x = CL_SetTheory_unitSet L` by
    (qx_gen_tac `x` >> strip_tac >> simp [Abbr `B`] >> first_x_assum irule >>
     gen_tac >> strip_tac >> qpat_x_assum `!vs. ~CL_Semantics_SpineFit L rho (h::ab) vs`
       (qspec_then `x::vs` mp_tac) >> simp [CL_Semantics_SpineFit_def]) >>
  `CL_SetModel_piV L A B = CL_SetModel_piR L 0 A B` by
    (irule CL_SetModel_piV_eq_zero >> simp [CL_SetTheory_mem_univZero, CL_SetTheory_Subset_def]) >>
  simp [CL_SetModel_piR_zero] >> irule CL_SetTheory_truthVal_eq_unitSet >>
  simp [] >> metis_tac [CL_SetTheory_pt_mem_unitSet]
QED

(* Lean: ConLeche.Semantics.mkPisAV_cons_eq  Semantics_Tower_TowerKit.lean:619 *)
Theorem CL_Semantics_mkPisAV_cons_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:CL_Term_Term) (A':CL_Term_Term) (ab:CL_Term_Term list) (ab':CL_Term_Term list) (rho:num -> 'V) (rho':num -> 'V) (n:num) (n':num).
       CL_Semantics_interp L rho (CL_Semantics_mkPisAV (A :: ab) (CL_Term_Term_sort n)) =
         CL_Semantics_interp L rho' (CL_Semantics_mkPisAV (A' :: ab') (CL_Term_Term_sort n')) ==>
       (!(vs:'V list).
          CL_Semantics_SpineFit L rho (A :: ab) vs ==>
          CL_Semantics_interp L rho A = CL_Semantics_interp L rho' A' /\
          (!(x:'V).
             L.Mem x (CL_Semantics_interp L rho A) ==>
             CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Semantics_mkPisAV ab (CL_Term_Term_sort n)) =
               CL_Semantics_interp L (CL_Semantics_cons x rho')
                 (CL_Semantics_mkPisAV ab' (CL_Term_Term_sort n')))))
Proof
  ACCEPT_TAC TowerKit9_cons_eq
QED

(* Lean: ConLeche.Semantics.mkPisAV_tail_eq  Semantics_Tower_TowerKit.lean:648 *)
Theorem CL_Semantics_mkPisAV_tail_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(pre:CL_Term_Term list) (pre':CL_Term_Term list) (ab:CL_Term_Term list) (ab':CL_Term_Term list) (rho:num -> 'V) (rho':num -> 'V) (vs:'V list) (n:num) (n':num).
       LENGTH pre = LENGTH pre' ==>
       LENGTH ab = LENGTH ab' ==>
       CL_Semantics_interp L rho (CL_Semantics_mkPisAV (pre ++ ab) (CL_Term_Term_sort n)) =
         CL_Semantics_interp L rho' (CL_Semantics_mkPisAV (pre' ++ ab') (CL_Term_Term_sort n')) ==>
       CL_Semantics_SpineFit L rho pre vs ==>
       CL_Semantics_SpineFit L rho' pre' vs ==>
       CL_Semantics_interp L (CL_Semantics_consList vs rho) (CL_Semantics_mkPisAV ab (CL_Term_Term_sort n)) =
         CL_Semantics_interp L (CL_Semantics_consList vs rho')
           (CL_Semantics_mkPisAV ab' (CL_Term_Term_sort n')))
Proof
  gen_tac >> strip_tac >> Induct_on `pre` >>
  rpt gen_tac >> Cases_on `pre'` >> Cases_on `vs` >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def] >>
  rpt strip_tac >>
  rename1 `CL_Semantics_SpineFit L (CL_Semantics_cons v rho) pre vs` >>
  rename1 `CL_Semantics_SpineFit L (CL_Semantics_cons v rho') pre' vs` >>
  rename1 `L.Mem v (CL_Semantics_interp L rho A)` >>
  rename1 `L.Mem v (CL_Semantics_interp L rho' A')` >>
  `CL_Semantics_interp L (CL_Semantics_cons v rho) (CL_Semantics_mkPisAV (pre ++ ab) (CL_Term_Term_sort n)) =
   CL_Semantics_interp L (CL_Semantics_cons v rho') (CL_Semantics_mkPisAV (pre' ++ ab') (CL_Term_Term_sort n'))` by
    (Cases_on `?ws. CL_Semantics_SpineFit L (CL_Semantics_cons v rho) (pre ++ ab) ws`
     >- (qpat_x_assum `?ws. _` strip_assume_tac >>
         `CL_Semantics_SpineFit L rho (A::(pre ++ ab)) (v::ws)` by simp [CL_Semantics_SpineFit_def] >>
         metis_tac [CL_Semantics_mkPisAV_cons_eq]) >>
     `~(?ws. CL_Semantics_SpineFit L (CL_Semantics_cons v rho') (pre' ++ ab') ws)` by
       (strip_tac >>
        `CL_Semantics_SpineFit L rho' (A'::(pre' ++ ab')) (v::ws)` by simp [CL_Semantics_SpineFit_def] >>
        `LENGTH (A'::(pre' ++ ab')) = LENGTH (A::(pre ++ ab))` by simp [] >>
        `CL_Semantics_SpineFit L rho (A::(pre ++ ab)) (v::ws)` by metis_tac [CL_Semantics_spineFit_of_mkPisAV_eq] >>
        fs [CL_Semantics_SpineFit_def] >> metis_tac []) >>
     metis_tac [CL_Semantics_mkPisAV_sort_eq_unitSet]) >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.sort_ne_zero_of_walk  Semantics_Tower_TowerKit.lean:680 *)
Theorem CL_Semantics_sort_ne_zero_of_walk:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ab:CL_Term_Term list) (rho:num -> 'V) (vs:'V list) (w:num) (w':num).
       CL_Semantics_SpineFit L rho ab vs ==>
       CL_SetModel_TowerEndsPt L (LENGTH ab)
         (CL_Semantics_interp L rho (CL_Semantics_mkPisAV ab (CL_Term_Term_sort w)))
         w' ==>
       w' <> 0 ==>
       w <> 0)
Proof
  metis_tac [CL_SetModel_TowerPath_ne_zero, CL_Semantics_towerPath_of_spineFit]
QED

(* Lean: ConLeche.Semantics.IsTy_mkPisAV_sort  Semantics_Tower_TowerKit.lean:686 *)
Theorem CL_Semantics_IsTy_mkPisAV_sort:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ds:CL_Term_Term list) (w:num) (rho:num -> 'V).
       CL_SetTheory_IsTy L (CL_Semantics_interp L rho (CL_Semantics_mkPisAV ds (CL_Term_Term_sort w))))
Proof
  rpt strip_tac >> Cases_on `ds` >>
  simp [CL_Semantics_mkPisAV_def, CL_Semantics_interp_def, CL_SetTheory_IsTy_univ, CL_SetModel_IsTy_piV]
QED

(* Lean: ConLeche.Semantics.SpineTy  Semantics_Tower_TowerKit.lean:702 *)
Definition CL_Semantics_SpineTy_def:
  ((CL_Semantics_SpineTy : 'V CL_SetTheory_ops -> (num -> 'V) -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (rho:num -> 'V)
     [] <=>
     T) /\
  ((CL_Semantics_SpineTy : 'V CL_SetTheory_ops -> (num -> 'V) -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (rho:num -> 'V)
     ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list)) <=>
     CL_SetTheory_IsTy L (CL_Semantics_interp L rho FF) /\
     (!(a:'V).
        L.Mem a (CL_Semantics_interp L rho FF) ==> CL_Semantics_SpineTy L (CL_Semantics_cons a rho) Fs))
End

(* Lean: ConLeche.Semantics.spineTy_of_wellDenoted_mkPisAV  Semantics_Tower_TowerKit.lean:708 *)
Theorem CL_Semantics_spineTy_of_wellDenoted_mkPisAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(B:CL_Term_Term) (ab:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_WellDenoted L rho (CL_Semantics_mkPisAV ab B) ==> CL_Semantics_SpineTy L rho ab)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `ab` >>
  simp [CL_Semantics_mkPisAV_def, CL_Semantics_SpineTy_def, CL_Semantics_WellDenoted_pi] >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.SpineTy.take  Semantics_Tower_TowerKit.lean:718 *)
Theorem CL_Semantics_SpineTy_take:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (rho:num -> 'V) (n:num).
       CL_Semantics_SpineTy L rho Fs ==> CL_Semantics_SpineTy L rho (TAKE n Fs))
Proof
  gen_tac >> strip_tac >> Induct_on `Fs` >>
  simp [CL_Semantics_SpineTy_def] >> rpt gen_tac >> Cases_on `n` >>
  simp [CL_Semantics_SpineTy_def, TAKE_def] >> metis_tac []
QED
