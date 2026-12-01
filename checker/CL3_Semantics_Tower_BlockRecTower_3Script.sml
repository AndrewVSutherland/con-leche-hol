Theory CL3_Semantics_Tower_BlockRecTower_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Core CLT_Term_Syntax CLT_Semantics_Interp CLT_Term_Subst
  CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted CL_Semantics_Kit_1 CL_Semantics_WellDenoted_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.getD_snoc_at  Semantics_Tower_BlockRecTower.lean:524 *)
Theorem CL_Semantics_getD_snoc_at:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(pre:'V list) (r:'V) (i:num).
       CL_List_getD (pre ++ [r]) (LENGTH pre + i) (CL_SetTheory_pt L) =
         CL_List_getD [r] i (CL_SetTheory_pt L))
Proof
  rpt strip_tac >> simp [CL_List_getD_def, oEL_THM, EL_APPEND_EQN] >>
  `~(LENGTH pre + i < LENGTH pre) /\ (LENGTH pre + i < LENGTH pre + 1 <=> i < 1)`
    by decide_tac >> simp []
QED

(* Lean: ConLeche.Semantics.getD_snoc_lt  Semantics_Tower_BlockRecTower.lean:529 *)
Theorem CL_Semantics_getD_snoc_lt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(pre:'V list) (r:'V) (i:num).
       i < LENGTH pre ==>
       CL_List_getD (pre ++ [r]) i (CL_SetTheory_pt L) = CL_List_getD pre i (CL_SetTheory_pt L))
Proof
  rpt strip_tac >> `i < LENGTH pre + 1` by decide_tac >>
  simp [CL_List_getD_def, oEL_THM, EL_APPEND_EQN]
QED

(* Lean: ConLeche.Semantics.spineFit_blockTs_go  Semantics_Tower_BlockRecTower.lean:533 *)
Theorem CL_Semantics_spineFit_blockTs_go:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (k:num) (TT:num -> CL_Term_Term) (n:num) (pre:'V list) (rs:'V list).
       LENGTH pre + n = k ==>
       LENGTH rs = n ==>
       (!(i:num).
          i < n ==>
          L.Mem (CL_List_getD rs i (CL_SetTheory_pt L)) (CL_Semantics_interp L rho (TT (LENGTH pre + i)))) ==>
       CL_Semantics_SpineFit L (CL_Semantics_consList pre rho)
         (MAP (\(mm:num). CL_Term_Term_liftN mm (TT mm) 0) (DROP (LENGTH pre) (COUNT_LIST k)))
         rs)
Proof
  rpt gen_tac >> strip_tac >> ntac 3 gen_tac >> Induct_on `n`
  >- (rpt gen_tac >> Cases_on `rs` >> simp [] >> strip_tac >>
      simp [CL_Semantics_blockTs_drop_nil, CL_Semantics_SpineFit_def])
  >> rpt gen_tac >> Cases_on `rs` >> simp [] >> rpt strip_tac
  >> `LENGTH pre < k` by decide_tac
  >> simp [CL_Semantics_blockTs_drop_cons, CL_Semantics_SpineFit_def,
           CL_Semantics_interp_liftN_consList, CL_Semantics_consList_snoc']
  >> conj_tac
  >- (qpat_x_assum `!i. _` (qspec_then `0` mp_tac) >>
      simp [CL_List_getD_def, oEL_def, CL_Option_getD_def])
  >> qpat_x_assum `!pre rs. _`
       (irule o SIMP_RULE (srw_ss ()) [] o Q.SPECL [`pre ++ [h]`,`t`])
  >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY decide_tac
  >> rpt strip_tac >> qpat_x_assum `!i. _` (qspec_then `SUC i` mp_tac)
  >> simp [CL_List_getD_def, CL_Option_getD_def, oEL_def, ADD1, AC ADD_ASSOC ADD_COMM]
QED

(* Lean: ConLeche.Semantics.spineFit_blockTs  Semantics_Tower_BlockRecTower.lean:558 *)
Theorem CL_Semantics_spineFit_blockTs:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (k:num) (TT:num -> CL_Term_Term) (rs:'V list).
       LENGTH rs = k ==>
       (!(mm:num).
          mm < k ==> L.Mem (CL_List_getD rs mm (CL_SetTheory_pt L)) (CL_Semantics_interp L rho (TT mm))) ==>
       CL_Semantics_SpineFit L rho (CL_Semantics_blockTsAV k TT) rs)
Proof
  rpt strip_tac >>
  drule CL_Semantics_spineFit_blockTs_go >>
  disch_then (qspecl_then [`rho`,`k`,`TT`,`k`,`[]`,`rs`] mp_tac) >>
  simp [CL_Semantics_blockTsAV_def, CL_Semantics_consList_def]
QED

(* Lean: ConLeche.Semantics.spineFit_blockTs_inv_go  Semantics_Tower_BlockRecTower.lean:565 *)
Theorem CL_Semantics_spineFit_blockTs_inv_go:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (k:num) (TT:num -> CL_Term_Term) (n:num) (pre:'V list) (rs:'V list).
       LENGTH pre + n = k ==>
       CL_Semantics_SpineFit L (CL_Semantics_consList pre rho)
         (MAP (\(mm:num). CL_Term_Term_liftN mm (TT mm) 0) (DROP (LENGTH pre) (COUNT_LIST k)))
         rs ==>
       LENGTH rs = n /\
       (!(i:num).
          i < n ==>
          L.Mem (CL_List_getD rs i (CL_SetTheory_pt L)) (CL_Semantics_interp L rho (TT (LENGTH pre + i)))))
Proof
  rpt gen_tac >> strip_tac >> ntac 3 gen_tac >> Induct_on `n`
  >- (rpt gen_tac >> Cases_on `rs` >> simp [] >> strip_tac >>
      simp [CL_Semantics_blockTs_drop_nil, CL_Semantics_SpineFit_def])
  >> rpt gen_tac >> Cases_on `rs` >> strip_tac
  >> `LENGTH pre < k` by decide_tac
  >> simp [CL_Semantics_blockTs_drop_cons, CL_Semantics_SpineFit_def,
           CL_Semantics_interp_liftN_consList, CL_Semantics_consList_snoc']
  >> strip_tac
  >> `LENGTH (pre ++ [h]) + n = k` by (simp [] >> decide_tac)
  >> qpat_x_assum `!pre rs. _` (qspecl_then [`pre ++ [h]`,`t`] mp_tac)
  >> simp [] >> strip_tac >> simp [] >> rpt strip_tac >> Cases_on `i`
  >> simp [CL_List_getD_def, CL_Option_getD_def, oEL_def, ADD1, AC ADD_ASSOC ADD_COMM]
  >> qpat_x_assum `!i. _` (qspec_then `n'` mp_tac)
  >> simp [CL_List_getD_def, CL_Option_getD_def, oEL_def, ADD1, AC ADD_ASSOC ADD_COMM]
QED

(* Lean: ConLeche.Semantics.spineFit_blockTs_inv  Semantics_Tower_BlockRecTower.lean:596 *)
Theorem CL_Semantics_spineFit_blockTs_inv:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (k:num) (TT:num -> CL_Term_Term) (rs:'V list).
       CL_Semantics_SpineFit L rho (CL_Semantics_blockTsAV k TT) rs ==>
       LENGTH rs = k /\
       (!(mm:num).
          mm < k ==> L.Mem (CL_List_getD rs mm (CL_SetTheory_pt L)) (CL_Semantics_interp L rho (TT mm))))
Proof
  rpt strip_tac >>
  drule CL_Semantics_spineFit_blockTs_inv_go >>
  disch_then (qspecl_then [`rho`,`k`,`TT`,`k`,`[]`,`rs`] mp_tac) >>
  gvs [CL_Semantics_blockTsAV_def, CL_Semantics_consList_def]
QED

(* Lean: ConLeche.Semantics.chainOk_block_go  Semantics_Tower_BlockRecTower.lean:603 *)
Theorem CL_Semantics_chainOk_block_go:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(s:num) (rho:num -> 'V) (k:num) (TT:num -> CL_Term_Term) (eqs:CL_Term_Term list).
       (!(mm:num).
          mm < k ==>
          L.Mem (CL_Semantics_interp L rho (TT mm)) (CL_SetTheory_univ L s) /\
          CL_Semantics_WellDenoted L rho (TT mm)) ==>
       (!(rs:'V list).
          LENGTH rs = k ==>
          (!(mm:num).
             mm < k ==> L.Mem (CL_List_getD rs mm (CL_SetTheory_pt L)) (CL_Semantics_interp L rho (TT mm))) ==>
          (!(e:CL_Term_Term).
             MEM e eqs ==>
             L.Mem (CL_Semantics_interp L (CL_Semantics_consList rs rho) e) (CL_SetTheory_univZero L) /\
             CL_Semantics_WellDenoted L (CL_Semantics_consList rs rho) e)) ==>
       (!(n:num) (pre:'V list).
          LENGTH pre + n = k ==>
          (!(mm:num).
             mm < LENGTH pre ==>
             L.Mem (CL_List_getD pre mm (CL_SetTheory_pt L)) (CL_Semantics_interp L rho (TT mm))) ==>
          CL_Semantics_ChainOk L s (CL_Semantics_consList pre rho)
            (MAP (\(mm:num). CL_Term_Term_liftN mm (TT mm) 0) (DROP (LENGTH pre) (COUNT_LIST k)))
            (CL_Semantics_andChainAV eqs)))
Proof
  rpt gen_tac >> strip_tac >> ntac 5 gen_tac >> ntac 2 disch_tac >> Induct_on `n`
  >- (simp [] >> rpt strip_tac >>
      simp [CL_Semantics_blockTs_drop_nil, CL_Semantics_ChainOk_def] >>
      drule CL_Semantics_andChainAV_facts >>
      disch_then (qspecl_then [`CL_Semantics_consList pre rho`,`eqs`] mp_tac) >>
      impl_tac >- metis_tac [] >> simp [])
  >> rpt strip_tac
  >> `LENGTH pre < k` by decide_tac
  >> simp [Q.SPECL [`k`,`TT`,`LENGTH pre`] CL_Semantics_blockTs_drop_cons,
           CL_Semantics_ChainOk_def, CL_Semantics_interp_liftN_consList,
           CL_Semantics_wd_liftN_consList, CL_Semantics_consList_snoc']
  >> `L.Mem (CL_Semantics_interp L rho (TT (LENGTH pre))) (CL_SetTheory_univ L s) /\
      CL_Semantics_WellDenoted L rho (TT (LENGTH pre))` by metis_tac []
  >> simp [] >> rpt strip_tac
  >> qpat_x_assum `!pre. LENGTH pre + n = k ==> _`
       (irule o SIMP_RULE (srw_ss ()) [] o Q.SPEC `pre ++ [r]`)
  >> rpt conj_tac >> TRY decide_tac
  >> rpt strip_tac >> Cases_on `mm < LENGTH pre`
  >- metis_tac [CL_Semantics_getD_snoc_lt]
  >> `mm = LENGTH pre` by decide_tac >> gvs []
  >> drule CL_Semantics_getD_snoc_at
  >> disch_then (qspecl_then [`pre`,`r`,`0`] mp_tac)
  >> simp [CL_List_getD_def, oEL_def, CL_Option_getD_def]
QED

(* Lean: ConLeche.Semantics.chainOk_block  Semantics_Tower_BlockRecTower.lean:634 *)
Theorem CL_Semantics_chainOk_block:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(s:num) (k:num) (rho:num -> 'V) (TT:num -> CL_Term_Term) (eqs:CL_Term_Term list).
       (!(mm:num).
          mm < k ==>
          L.Mem (CL_Semantics_interp L rho (TT mm)) (CL_SetTheory_univ L s) /\
          CL_Semantics_WellDenoted L rho (TT mm)) ==>
       (!(rs:'V list).
          LENGTH rs = k ==>
          (!(mm:num).
             mm < k ==> L.Mem (CL_List_getD rs mm (CL_SetTheory_pt L)) (CL_Semantics_interp L rho (TT mm))) ==>
          (!(e:CL_Term_Term).
             MEM e eqs ==>
             L.Mem (CL_Semantics_interp L (CL_Semantics_consList rs rho) e) (CL_SetTheory_univZero L) /\
             CL_Semantics_WellDenoted L (CL_Semantics_consList rs rho) e)) ==>
       CL_Semantics_ChainOk L s rho (CL_Semantics_blockTsAV k TT) (CL_Semantics_andChainAV eqs))
Proof
  rpt strip_tac >>
  qpat_assum `CL_SetTheory L` (fn hL =>
    qpat_assum `!mm. mm < k ==> _` (fn ht =>
    qpat_assum `!rs. LENGTH rs = k ==> _` (fn heq =>
      mp_tac (Q.SPECL [`k`,`[]`]
        (MP (MP (Q.SPECL [`s`,`rho`,`k`,`TT`,`eqs`]
          (MATCH_MP CL_Semantics_chainOk_block_go hL)) ht) heq))))) >>
  simp [CL_Semantics_blockTsAV_def, CL_Semantics_consList_def]
QED

(* Lean: ConLeche.Semantics.range_map_getD  Semantics_Tower_BlockRecTower.lean:642 *)
Theorem CL_Semantics_range_map_getD:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rs:'V list) (k:num).
       LENGTH rs = k ==> MAP (\(mm:num). CL_List_getD rs mm (CL_SetTheory_pt L)) (COUNT_LIST k) = rs)
Proof
  rpt strip_tac >> gvs [] >>
  simp [LIST_EQ_REWRITE, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST,
        CL_List_getD_def, oEL_THM, CL_Option_getD_def]
QED

(* Lean: ConLeche.Semantics.blockRecAVI_facts  Semantics_Tower_BlockRecTower.lean:651 *)
Theorem CL_Semantics_blockRecAVI_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(s:num) (k:num) (TT:num -> CL_Term_Term) (eqs:CL_Term_Term list) (rho:num -> 'V).
       (!(mm:num).
          mm < k ==>
          L.Mem (CL_Semantics_interp L rho (TT mm)) (CL_SetTheory_univ L s) /\
          CL_Semantics_WellDenoted L rho (TT mm)) ==>
       (!(rs:'V list).
          LENGTH rs = k ==>
          (!(mm:num).
             mm < k ==> L.Mem (CL_List_getD rs mm (CL_SetTheory_pt L)) (CL_Semantics_interp L rho (TT mm))) ==>
          (!(e:CL_Term_Term).
             MEM e eqs ==>
             L.Mem (CL_Semantics_interp L (CL_Semantics_consList rs rho) e) (CL_SetTheory_univZero L) /\
             CL_Semantics_WellDenoted L (CL_Semantics_consList rs rho) e)) ==>
       (!(cand:num -> 'V).
          (!(mm:num). mm < k ==> L.Mem (cand mm) (CL_Semantics_interp L rho (TT mm))) ==>
          (!(e:CL_Term_Term).
             MEM e eqs ==>
             L.Mem (CL_SetTheory_pt L)
               (CL_Semantics_interp L (CL_Semantics_consList (MAP cand (COUNT_LIST k)) rho) e)) ==>
          (?(a:num -> 'V).
             (!(mm:num).
                mm < k ==>
                L.Mem (a mm) (CL_Semantics_interp L rho (TT mm)) /\
                CL_Semantics_interp L rho (CL_Semantics_blockRecAVI s k TT eqs mm) = a mm /\
                CL_Semantics_WellDenoted L rho (CL_Semantics_blockRecAVI s k TT eqs mm)) /\
             (!(e:CL_Term_Term).
                MEM e eqs ==>
                L.Mem (CL_SetTheory_pt L)
                  (CL_Semantics_interp L (CL_Semantics_consList (MAP a (COUNT_LIST k)) rho) e)))))
Proof
  rpt strip_tac >>
  `CL_Semantics_ChainOk L s rho (CL_Semantics_blockTsAV k TT)
       (CL_Semantics_andChainAV eqs)`
    by (irule CL_Semantics_chainOk_block >> simp [] >> metis_tac []) >>
  `LENGTH (MAP cand (COUNT_LIST k)) = k` by simp [LENGTH_COUNT_LIST] >>
  `!mm. mm < k ==>
       L.Mem (CL_List_getD (MAP cand (COUNT_LIST k)) mm (CL_SetTheory_pt L))
         (CL_Semantics_interp L rho (TT mm))`
    by (simp [CL_List_getD_def, oEL_THM, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST, CL_Option_getD_def]) >>
  `CL_Semantics_SpineFit L rho (CL_Semantics_blockTsAV k TT) (MAP cand (COUNT_LIST k))`
    by (irule CL_Semantics_spineFit_blockTs >> simp []) >>
  `L.Mem (CL_SetTheory_pt L)
      (CL_Semantics_interp L (CL_Semantics_consList (MAP cand (COUNT_LIST k)) rho)
        (CL_Semantics_andChainAV eqs))`
    by (drule CL_Semantics_pt_mem_andChainAV_iff >>
        disch_then (qspecl_then [`CL_Semantics_consList (MAP cand (COUNT_LIST k)) rho`, `eqs`] mp_tac) >>
        impl_tac >- metis_tac [] >> simp []) >>
  `?x. L.Mem x (CL_Semantics_sigChainV L s rho (CL_Semantics_blockTsAV k TT)
       (CL_Semantics_andChainAV eqs))`
    by (irule CL_Semantics_sigChainV_inhabited >> simp [] >>
        qexists_tac `MAP cand (COUNT_LIST k)` >> simp []) >>
  qpat_assum `CL_SetTheory L` (fn hL =>
    mp_tac (Q.SPECL [`s`,`rho`,`CL_Semantics_blockTsAV k TT`, `CL_Semantics_andChainAV eqs`]
      (MATCH_MP CL_Semantics_sigChain_choice hL))) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- metis_tac [] >>
  simp [CL_Semantics_blockTsAV_length, GSYM CL_Semantics_blockRecAVI_def] >> strip_tac >>
  qpat_assum `CL_SetTheory L` (fn hL =>
    qpat_assum `CL_Semantics_SpineFit L rho (CL_Semantics_blockTsAV k TT) rs`
      (mp_tac o MP (Q.SPECL [`rho`,`k`,`TT`,`rs`]
        (MATCH_MP CL_Semantics_spineFit_blockTs_inv hL)))) >>
  strip_tac >>
  qexists_tac `\mm. CL_List_getD rs mm (CL_SetTheory_pt L)` >> conj_tac
  >- metis_tac [] >>
  simp [CL_Semantics_range_map_getD] >>
  drule CL_Semantics_pt_mem_andChainAV_iff >>
  disch_then (qspecl_then [`CL_Semantics_consList rs rho`, `eqs`] mp_tac) >>
  impl_tac >- metis_tac [] >> simp []
QED

(* Lean: ConLeche.Semantics.instsAV  Semantics_Tower_BlockRecTower.lean:736 *)
Definition CL_Semantics_instsAV_def:
  (CL_Semantics_instsAV : num -> CL_Term_Term list -> CL_Term_Term -> CL_Term_Term) _ [] (e:CL_Term_Term) =
    e /\
  (CL_Semantics_instsAV : num -> CL_Term_Term list -> CL_Term_Term -> CL_Term_Term) (d:num)
    ((v:CL_Term_Term) :: (vs:CL_Term_Term list))
    (e:CL_Term_Term) =
    CL_Term_Term_inst (CL_Semantics_instsAV (d + 1) vs e) (CL_Term_Term_liftN d v 0) 0
End

Theorem blockRecTower_append_singleton[local]:
  (pre ++ [h]) ++ tl = pre ++ (h::tl)
Proof
  REWRITE_TAC [GSYM APPEND_ASSOC, APPEND]
QED

(* Lean: ConLeche.Semantics.interp_instsAV_go  Semantics_Tower_BlockRecTower.lean:743 *)
Theorem CL_Semantics_interp_instsAV_go:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(vs:CL_Term_Term list) (pre:'V list) (e:CL_Term_Term) (rho:num -> 'V).
       CL_Semantics_interp L (CL_Semantics_consList pre rho) (CL_Semantics_instsAV (LENGTH pre) vs e) =
         CL_Semantics_interp L (CL_Semantics_consList (pre ++ MAP (CL_Semantics_interp L rho) vs) rho) e)
Proof
  rpt gen_tac >> strip_tac >> Induct_on `vs` >>
  simp [CL_Semantics_instsAV_def, CL_Semantics_interp_inst0,
        CL_Semantics_interp_liftN_consList, CL_Semantics_consList_snoc'] >>
  rpt gen_tac >>
  first_x_assum (qspecl_then [`pre ++ [CL_Semantics_interp L rho h]`,`e`,`rho`] mp_tac) >>
  simp [blockRecTower_append_singleton]
QED

(* Lean: ConLeche.Semantics.interp_instsAV  Semantics_Tower_BlockRecTower.lean:756 *)
Theorem CL_Semantics_interp_instsAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(vs:CL_Term_Term list) (e:CL_Term_Term) (rho:num -> 'V).
       CL_Semantics_interp L rho (CL_Semantics_instsAV 0 vs e) =
         CL_Semantics_interp L (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) vs) rho) e)
Proof
  rpt strip_tac >> drule CL_Semantics_interp_instsAV_go >>
  disch_then (qspecl_then [`vs`,`[]`,`e`,`rho`] mp_tac) >>
  simp [CL_Semantics_consList_def]
QED

(* Lean: ConLeche.Semantics.wd_instsAV_go  Semantics_Tower_BlockRecTower.lean:765 *)
Theorem CL_Semantics_wd_instsAV_go:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(vs:CL_Term_Term list) (pre:'V list) (e:CL_Term_Term) (rho:num -> 'V).
       (!(v:CL_Term_Term). MEM v vs ==> CL_Semantics_WellDenoted L rho v) ==>
       (CL_Semantics_WellDenoted L (CL_Semantics_consList pre rho) (CL_Semantics_instsAV (LENGTH pre) vs e) <=>
          CL_Semantics_WellDenoted L (CL_Semantics_consList (pre ++ MAP (CL_Semantics_interp L rho) vs) rho)
            e))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `vs` >>
  simp [CL_Semantics_instsAV_def] >> rpt strip_tac >>
  `CL_Semantics_WellDenoted L (CL_Semantics_consList pre rho)
      (CL_Term_Term_liftN (LENGTH pre) h 0)`
    by (simp [CL_Semantics_wd_liftN_consList] >> metis_tac []) >>
  simp [CL_Semantics_WellDenoted_inst0, CL_Semantics_interp_liftN_consList,
        CL_Semantics_consList_snoc'] >>
  qpat_x_assum `!pre e rho. _`
    (qspecl_then [`pre ++ [CL_Semantics_interp L rho h]`,`e`,`rho`] mp_tac) >>
  simp [blockRecTower_append_singleton]
QED

(* Lean: ConLeche.Semantics.wd_instsAV  Semantics_Tower_BlockRecTower.lean:780 *)
Theorem CL_Semantics_wd_instsAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(vs:CL_Term_Term list) (e:CL_Term_Term) (rho:num -> 'V).
       (!(v:CL_Term_Term). MEM v vs ==> CL_Semantics_WellDenoted L rho v) ==>
       (CL_Semantics_WellDenoted L rho (CL_Semantics_instsAV 0 vs e) <=>
          CL_Semantics_WellDenoted L (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) vs) rho) e))
Proof
  rpt strip_tac >> drule CL_Semantics_wd_instsAV_go >>
  disch_then (qspecl_then [`vs`,`[]`,`e`,`rho`] mp_tac) >>
  simp [CL_Semantics_consList_def]
QED
