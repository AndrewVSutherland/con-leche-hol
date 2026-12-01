Theory CL3_SetModel_Tower_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Univ CLT_SetModel_Tower CLT_SetTheory_Core CLT_SetModel_Ops CL_SetTheory_Derive_Pt_1
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Graphs CL_SetModel_Ops_1 CL_SetTheory_Derive_Graphs_2
  CL_SetTheory_Derive_Pt_2 CLT_SetTheory_Derive_TypeU CL_SetTheory_Derive_Univ_1 CL_SetTheory_Derive_TypeU_1
  CL_SetTheory_Derive_Pair_1 CL_SetTheory_Derive_Graphs_1 CLT_SetTheory_Derive_Pair CL_SetTheory_Derive_Empty_1
  CL3_SetTheory_Derive_Univ_1 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetModel.TowerPath  SetModel_Tower.lean:43 *)
Inductive CL_SetModel_TowerPath:
[CL_SetModel_TowerPath_zero:]
  (!(n:num). CL_SetModel_TowerPath L 0 (CL_SetTheory_univ L n) n)
[CL_SetModel_TowerPath_succ:]
  (!(k:num) (n:num) (A:'V) (a:'V) (B:'V -> 'V).
     (!(x:'V). L.Mem x A ==> CL_SetModel_TowerEnds L k (B x) n) /\
     L.Mem a A /\
     CL_SetModel_TowerPath L k (B a) n ==>
     CL_SetModel_TowerPath L (k + 1) (CL_SetModel_piV L A B) n)
End

(* Lean: ConLeche.SetModel.piV_nonempty  SetModel_Tower.lean:50 *)
Theorem CL_SetModel_piV_nonempty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (B:'V -> 'V).
       (!(x:'V). L.Mem x A ==> (?(y:'V). L.Mem y (B x))) ==> (?(f:'V). L.Mem f (CL_SetModel_piV L A B)))
Proof
  rpt strip_tac >> simp [CL_SetModel_piV_def] >>
  Cases_on `CL_SetModel_propN L A B = 0`
  >- (asm_simp_tac bool_ss [] >> qexists_tac `CL_SetTheory_pt L` >>
      irule CL_SetModel_pt_mem_piR_zero >> simp []) >>
  asm_simp_tac bool_ss [CL_SetModel_piR_pos] >>
  qexists_tac `CL_SetTheory_graph L (\x. @y. L.Mem y (B x)) A` >>
  irule CL_SetTheory_graph_mem_piSet >> simp [] >>
  rpt strip_tac >> SELECT_ELIM_TAC >> metis_tac []
QED

(* Lean: ConLeche.SetModel.univ_nonempty  SetModel_Tower.lean:64 *)
Theorem CL_SetModel_univ_nonempty:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> (!(n:num). ?(y:'V). L.Mem y (CL_SetTheory_univ L n))
Proof
  rpt strip_tac >> qexists_tac `CL_SetTheory_unitSet L` >>
  `L.Mem (CL_SetTheory_unitSet L) (CL_SetTheory_univ L 0)` by
    simp [CL_SetTheory_univ_zero, CL_SetTheory_mem_univZero, CL_SetTheory_Subset_def] >>
  `CL_SetTheory_Subset L (CL_SetTheory_univ L 0) (CL_SetTheory_univ L n)` by
    simp [CL_SetTheory_univ_mono] >>
  fs [CL_SetTheory_Subset_def]
QED

(* Lean: ConLeche.SetModel.TowerEnds.nonempty  SetModel_Tower.lean:68 *)
Theorem CL_SetModel_TowerEnds_nonempty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(k:num) (X:'V) (n:num). CL_SetModel_TowerEnds L k X n ==> (?(y:'V). L.Mem y X))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `k` >>
  simp [CL_SetModel_TowerEnds_def, CL_SetModel_univ_nonempty] >>
  rpt strip_tac >> gvs [] >> irule CL_SetModel_piV_nonempty >> simp [] >>
  metis_tac []
QED

(* Lean: ConLeche.SetModel.not_mem_univZero_of  SetModel_Tower.lean:73 *)
Theorem CL_SetModel_not_mem_univZero_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(X:'V). CL_SetTheory_Strict L X ==> (?(y:'V). L.Mem y X) ==> ~L.Mem X (CL_SetTheory_univZero L))
Proof
  simp [CL_SetTheory_Strict_def] >> rpt strip_tac >>
  metis_tac [CL_SetTheory_eq_pt_of_mem_univZero]
QED

(* Lean: ConLeche.SetModel.TowerPath.strict  SetModel_Tower.lean:80 *)
Theorem CL_SetModel_TowerPath_strict:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(k:num) (X:'V) (n:num). CL_SetModel_TowerPath L k X n ==> CL_SetTheory_Strict L X)
Proof
  rpt gen_tac >> strip_tac >> ho_match_mp_tac CL_SetModel_TowerPath_ind >>
  simp [CL_SetTheory_strict_univ] >> rpt strip_tac >>
  `~L.Mem (B a) (CL_SetTheory_univZero L)` by
    metis_tac [CL_SetModel_not_mem_univZero_of, CL_SetModel_TowerEnds_nonempty] >>
  `~(!x. L.Mem x A ==> L.Mem (B x) (CL_SetTheory_univZero L))` by metis_tac [] >>
  simp [CL_SetModel_piV_def, CL_SetModel_propN_def, CL_SetModel_piR_pos, CL_SetTheory_strict_piSet]
QED

(* Lean: ConLeche.SetModel.piV_eq_piSet_of  SetModel_Tower.lean:90 *)
Theorem CL_SetModel_piV_eq_piSet_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (B:'V -> 'V).
       CL_SetTheory_Strict L (CL_SetModel_piV L A B) ==>
       (?(y:'V). L.Mem y (CL_SetModel_piV L A B)) ==>
       CL_SetModel_piV L A B = CL_SetTheory_piSet L A B)
Proof
  rpt gen_tac >> strip_tac >> rw [CL_SetModel_piV_def] >>
  Cases_on `CL_SetModel_propN L A B = 0` >> simp [CL_SetModel_piR_pos] >>
  fs [] >> metis_tac [CL_SetModel_not_mem_univZero_of, CL_SetModel_piR_zero_mem_univZero]
QED

Theorem tower_graph_through:
  !L C D a y. CL_SetTheory L ==>
    (!x. L.Mem x C ==> ?z. L.Mem z (D x)) ==>
    L.Mem a C ==> L.Mem y (D a) ==>
    ?f. L.Mem f (CL_SetTheory_piSet L C D) /\
        L.Mem (CL_SetTheory_kpair L a y) f
Proof
  rpt strip_tac >>
  qexists_tac `CL_SetTheory_graph L
    (\x. if x = a then y else @z. L.Mem z (D x)) C` >>
  conj_tac
  >- (irule CL_SetTheory_graph_mem_piSet >> simp [] >>
      rw [] >> SELECT_ELIM_TAC >> metis_tac []) >>
  simp [CL_SetTheory_mem_graph] >> qexists_tac `a` >> simp []
QED

Theorem tower_piSet_pair:
  !L C D f a y. CL_SetTheory L ==>
    L.Mem f (CL_SetTheory_piSet L C D) ==>
    L.Mem (CL_SetTheory_kpair L a y) f ==>
    L.Mem a C /\ L.Mem y (D a)
Proof
  rpt gen_tac >> strip_tac >>
  simp [CL_SetTheory_mem_piSet, CL_SetTheory_Subset_def] >>
  rpt disch_tac >> fs [] >>
  `L.Mem (CL_SetTheory_kpair L a y) (CL_SetTheory_sigmaPairs L C D)` by metis_tac [] >>
  qspecl_then [`L`, `C`, `CL_SetTheory_kpair L a y`, `D`] mp_tac CL_SetTheory_mem_sigmaPairs >>
  simp [] >> rpt strip_tac >> metis_tac [CL_SetTheory_kpair_inj]
QED

Theorem tower_piSet_transfer:
  !L C D C' D' a y. CL_SetTheory L ==>
    CL_SetTheory_piSet L C D = CL_SetTheory_piSet L C' D' ==>
    (!x. L.Mem x C ==> ?z. L.Mem z (D x)) ==>
    L.Mem a C ==> L.Mem y (D a) ==> L.Mem a C' /\ L.Mem y (D' a)
Proof
  rpt strip_tac >>
  qspecl_then [`L`, `C`, `D`, `a`, `y`] mp_tac tower_graph_through >> simp [] >>
  rpt strip_tac >>
  qspecl_then [`L`, `C'`, `D'`, `f`, `a`, `y`] mp_tac tower_piSet_pair >>
  metis_tac []
QED

(* Lean: ConLeche.SetModel.piSet_inj  SetModel_Tower.lean:103 *)
Theorem CL_SetModel_piSet_inj:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (A':'V) (a:'V) (B:'V -> 'V) (B':'V -> 'V).
       CL_SetTheory_piSet L A B = CL_SetTheory_piSet L A' B' ==>
       (!(x:'V). L.Mem x A ==> (?(y:'V). L.Mem y (B x))) ==>
       L.Mem a A ==>
       L.Mem a A' /\ B a = B' a)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  `?y. L.Mem y (B a)` by metis_tac [] >>
  qspecl_then [`L`, `A`, `B`, `a`, `y`] mp_tac tower_graph_through >> simp [] >>
  rpt strip_tac >>
  `L.Mem f (CL_SetTheory_piSet L A' B')` by metis_tac [] >>
  `!x. L.Mem x A' ==> ?z. L.Mem z (B' x)` by
    metis_tac [CL_SetTheory_app_mem_of_mem_piSet] >>
  `L.Mem a A'` by
    (qspecl_then [`L`, `A'`, `B'`, `f`, `a`, `y`] mp_tac tower_piSet_pair >> simp []) >>
  simp [] >>
  `!u v. (!z. L.Mem z u <=> L.Mem z v) ==> u = v` by fs [CL_SetTheory_def] >>
  first_x_assum irule >> gen_tac >> eq_tac >> disch_tac
  >- (qspecl_then [`L`, `A`, `B`, `A'`, `B'`, `a`, `z`] mp_tac tower_piSet_transfer >>
      metis_tac []) >>
  qspecl_then [`L`, `A'`, `B'`, `A`, `B`, `a`, `z`] mp_tac tower_piSet_transfer >>
  metis_tac []
QED

(* Lean: ConLeche.SetModel.TowerPath.univ_eq  SetModel_Tower.lean:142 *)
Theorem CL_SetModel_TowerPath_univ_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (X:'V) (n:num) (m:num).
       CL_SetModel_TowerPath L k X n ==>
       CL_SetModel_TowerEndsPt L k X m ==>
       CL_SetTheory_univ L n = CL_SetTheory_univ L m)
Proof
  rpt gen_tac >> strip_tac >>
  qsuff_tac `!k X n. CL_SetModel_TowerPath L k X n ==>
    !m. CL_SetModel_TowerEndsPt L k X m ==>
        CL_SetTheory_univ L n = CL_SetTheory_univ L m`
  >- metis_tac [] >>
  ho_match_mp_tac CL_SetModel_TowerPath_strongind >> conj_tac
  >- (simp [CL_SetModel_TowerEndsPt_def] >>
      metis_tac [CL_SetTheory_strict_univ, CL_SetTheory_Strict_def]) >>
  rpt strip_tac >>
  `CL_SetTheory_Strict L (CL_SetModel_piV L A B)` by
    metis_tac [CL_SetModel_TowerPath_strict, CL_SetModel_TowerPath_succ] >>
  `CL_SetModel_piV L A B <> CL_SetTheory_pt L` by fs [CL_SetTheory_Strict_def] >>
  fs [GSYM ADD1, CL_SetModel_TowerEndsPt_def] >>
  `!x. L.Mem x A ==> ?y. L.Mem y (B x)` by metis_tac [CL_SetModel_TowerEnds_nonempty] >>
  `?y. L.Mem y (CL_SetModel_piV L A B)` by metis_tac [CL_SetModel_piV_nonempty] >>
  `CL_SetTheory_piSet L A B = CL_SetTheory_piSet L A' B'` by
    metis_tac [CL_SetModel_piV_eq_piSet_of] >>
  qspecl_then [`L`] mp_tac CL_SetModel_piSet_inj >> simp [] >>
  disch_then (qspecl_then [`A`, `A'`, `a`, `B`, `B'`] mp_tac) >>
  simp [] >> metis_tac []
QED

(* Lean: ConLeche.SetModel.univ_ne_zero  SetModel_Tower.lean:157 *)
Theorem CL_SetModel_univ_ne_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(n:num). n <> 0 ==> CL_SetTheory_univ L n <> CL_SetTheory_univ L 0)
Proof
  rpt strip_tac >>
  `?j. n = j + 1` by (Cases_on `n` >> fs [ADD1]) >> qpat_x_assum `n = j + 1` SUBST_ALL_TAC >>
  `L.Mem (CL_SetTheory_univZero L) (CL_SetTheory_tg L (j + 1))` by
    simp [CL_SetTheory_univZero_mem_tg_succ] >>
  `CL_SetTheory_univ L 0 = CL_SetTheory_univZero L` by simp [CL_SetTheory_univ_zero] >>
  `CL_SetTheory_Strict L (CL_SetTheory_univZero L)` by
    metis_tac [CL_SetTheory_strict_univ] >>
  `L.Mem (CL_SetTheory_univZero L) (CL_SetTheory_univ L (j + 1))` by
    metis_tac [CL_SetTheory_mem_univ_of_tg_strict] >>
  metis_tac [CL_SetTheory_not_mem_self]
QED

(* Lean: ConLeche.SetModel.TowerPath.ne_zero  SetModel_Tower.lean:166 *)
Theorem CL_SetModel_TowerPath_ne_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (X:'V) (n:num) (m:num).
       CL_SetModel_TowerPath L k X n ==> CL_SetModel_TowerEndsPt L k X m ==> m <> 0 ==> n <> 0)
Proof
  metis_tac [CL_SetModel_TowerPath_univ_eq, CL_SetModel_univ_ne_zero]
QED

(* Lean: ConLeche.SetModel.TowerPath.eq_zero  SetModel_Tower.lean:173 *)
Theorem CL_SetModel_TowerPath_eq_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (X:'V) (m:num). CL_SetModel_TowerPath L k X 0 ==> CL_SetModel_TowerEndsPt L k X m ==> m = 0)
Proof
  metis_tac [CL_SetModel_TowerPath_ne_zero]
QED
