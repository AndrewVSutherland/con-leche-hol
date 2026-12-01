Theory CL3_SetTheory_Derive_Sigma_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Sigma CLT_SetTheory_Core CLT_SetTheory_Derive_Pt
  CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_SetTheory_Derive_Graphs_1 CLT_SetTheory_Derive_Pair CL_SetTheory_Derive_Pair_1
  CLT_SetTheory_Derive_Univ CL_SetTheory_Derive_Tg_1 CL_SetTheory_Derive_Univ_1 CLT_SetTheory_Derive_Tg
  CL_SetTheory_Derive_TypeU_1 CLT_SetTheory_Derive_TypeU
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.sigmaSet_zero  SetTheory_Derive_Sigma.lean:45 *)
Theorem CL_SetTheory_sigmaSet_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (B:'V -> 'V).
       CL_SetTheory_sigmaSet L 0 A B =
         CL_SetTheory_truthVal L (?(x:'V). L.Mem x A /\ (?(y:'V). L.Mem y (B x))))
Proof
  simp [CL_SetTheory_sigmaSet_def]
QED

(* Lean: ConLeche.SetTheory.sigmaSet_pos  SetTheory_Derive_Sigma.lean:49 *)
Theorem CL_SetTheory_sigmaSet_pos:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==> (!(A:'V) (B:'V -> 'V). CL_SetTheory_sigmaSet L w A B = CL_SetTheory_sigmaPairs L A B))
Proof
  simp [CL_SetTheory_sigmaSet_def]
QED

(* Lean: ConLeche.SetTheory.sigma_congr  SetTheory_Derive_Sigma.lean:53 *)
Theorem CL_SetTheory_sigma_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (A:'V) (B:'V -> 'V) (B':'V -> 'V).
       (!(x:'V). L.Mem x A ==> B x = B' x) ==>
       CL_SetTheory_sigmaSet L w A B = CL_SetTheory_sigmaSet L w A B')
Proof
  rpt strip_tac >> Cases_on `w = 0` >>
  simp [CL_SetTheory_sigmaSet_def, CL_SetTheory_sigmaPairs_congr] >>
  AP_TERM_TAC >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.spair_mem  SetTheory_Derive_Sigma.lean:63 *)
Theorem CL_SetTheory_spair_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (A:'V) (B:'V -> 'V) (a:'V) (b:'V).
       w <> 0 ==>
       L.Mem a A ==>
       L.Mem b (B a) ==>
       L.Mem (CL_SetTheory_spair L a b) (CL_SetTheory_sigmaSet L w A B))
Proof
  rpt strip_tac >> simp [CL_SetTheory_sigmaSet_def, CL_SetTheory_spair_def, CL_SetTheory_mem_sigmaPairs] >>
  metis_tac []
QED

(* Lean: ConLeche.SetTheory.pt_mem_sigma  SetTheory_Derive_Sigma.lean:68 *)
Theorem CL_SetTheory_pt_mem_sigma:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (B:'V -> 'V) (a:'V) (b:'V).
       L.Mem a A ==> L.Mem b (B a) ==> L.Mem (CL_SetTheory_pt L) (CL_SetTheory_sigmaSet L 0 A B))
Proof
  rpt strip_tac >> simp [CL_SetTheory_sigmaSet_zero] >>
  irule CL_SetTheory_pt_mem_truthVal >>
  metis_tac []
QED

(* Lean: ConLeche.SetTheory.mem_sigma_elim  SetTheory_Derive_Sigma.lean:73 *)
Theorem CL_SetTheory_mem_sigma_elim:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (A:'V) (B:'V -> 'V) (t:'V).
       L.Mem t (CL_SetTheory_sigmaSet L w A B) ==>
       (?(a:'V) (b:'V).
          L.Mem a A /\
          L.Mem b (B a) /\
          (w = 0 ==> t = CL_SetTheory_pt L) /\
          (w <> 0 ==> t = CL_SetTheory_spair L a b)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  Cases_on `w = 0` >>
  simp [CL_SetTheory_sigmaSet_def, CL_SetTheory_mem_truthVal,
        CL_SetTheory_mem_sigmaPairs, CL_SetTheory_spair_def] >>
  metis_tac []
QED

Theorem sigma_kpair_exists[local]:
  !L a b. ?x y. CL_SetTheory_kpair L a b = CL_SetTheory_kpair L x y
Proof
  rpt gen_tac >> qexistsl_tac [`a`, `b`] >> simp []
QED

(* Lean: ConLeche.SetTheory.sfst_spair  SetTheory_Derive_Sigma.lean:85 *)
Theorem CL_SetTheory_sfst_spair:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(a:'V) (b:'V). CL_SetTheory_sfst L (CL_SetTheory_spair L a b) = a)
Proof
  rpt strip_tac >>
  simp [CL_SetTheory_spair_def, CL_SetTheory_sfst_def, sigma_kpair_exists] >>
  ho_match_mp_tac SELECT_UNIQUE >> BETA_TAC >> metis_tac [CL_SetTheory_kpair_inj]
QED

(* Lean: ConLeche.SetTheory.ssnd_spair  SetTheory_Derive_Sigma.lean:93 *)
Theorem CL_SetTheory_ssnd_spair:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(a:'V) (b:'V). CL_SetTheory_ssnd L (CL_SetTheory_spair L a b) = b)
Proof
  rpt strip_tac >>
  `(@x. ?y. CL_SetTheory_kpair L a b = CL_SetTheory_kpair L x y) = a` by
    (drule CL_SetTheory_sfst_spair >>
     disch_then (qspecl_then [`a`, `b`] mp_tac) >>
     simp [CL_SetTheory_spair_def, CL_SetTheory_sfst_def, sigma_kpair_exists]) >>
  simp [CL_SetTheory_spair_def, CL_SetTheory_ssnd_def, sigma_kpair_exists] >>
  ho_match_mp_tac SELECT_UNIQUE >> BETA_TAC >> metis_tac [CL_SetTheory_kpair_inj]
QED

(* Lean: ConLeche.SetTheory.spair_eq_kpair  SetTheory_Derive_Sigma.lean:101 *)
Theorem CL_SetTheory_spair_eq_kpair:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(a:'V) (b:'V). CL_SetTheory_spair L a b = CL_SetTheory_kpair L a b)
Proof
  simp [CL_SetTheory_spair_def]
QED

(* Lean: ConLeche.SetTheory.sfst_kpair  SetTheory_Derive_Sigma.lean:102 *)
Theorem CL_SetTheory_sfst_kpair:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(a:'V) (b:'V). CL_SetTheory_sfst L (CL_SetTheory_kpair L a b) = a)
Proof
  simp [GSYM CL_SetTheory_spair_def, CL_SetTheory_sfst_spair]
QED

(* Lean: ConLeche.SetTheory.ssnd_kpair  SetTheory_Derive_Sigma.lean:103 *)
Theorem CL_SetTheory_ssnd_kpair:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(a:'V) (b:'V). CL_SetTheory_ssnd L (CL_SetTheory_kpair L a b) = b)
Proof
  simp [GSYM CL_SetTheory_spair_def, CL_SetTheory_ssnd_spair]
QED

Theorem sigma_pairs_strict[local]:
  !L A B. CL_SetTheory L ==> CL_SetTheory_Strict L (CL_SetTheory_sigmaPairs L A B)
Proof
  rpt strip_tac >> simp [CL_SetTheory_Strict_def] >> conj_tac
  >- (drule CL_SetTheory_mem_sigmaPairs >>
      disch_then (qspecl_then [`A`, `CL_SetTheory_ptTag L`, `B`] assume_tac) >>
      metis_tac [CL_SetTheory_ptTag_mem_pt, CL_SetTheory_ptTag_ne_kpair]) >>
  simp [CL_SetTheory_mem_sigmaPairs] >> metis_tac [CL_SetTheory_pt_ne_kpair]
QED

(* Lean: ConLeche.SetTheory.sigma_mem_univ_tg  SetTheory_Derive_Sigma.lean:117 *)
Theorem CL_SetTheory_sigma_mem_univ_tg:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (v:num) (A:'V) (B:'V -> 'V).
       L.Mem A (CL_SetTheory_tg L u) ==>
       (!(x:'V). L.Mem x A ==> L.Mem (B x) (CL_SetTheory_tg L v)) ==>
       L.Mem (CL_SetTheory_sigmaSet L (MAX u v) A B) (CL_SetTheory_univ L (MAX u v)))
Proof
  rpt strip_tac >> Cases_on `MAX u v = 0`
  >- simp [CL_SetTheory_sigmaSet_zero, CL_SetTheory_univ_zero,
           CL_SetTheory_truthVal_mem_univZero] >>
  simp [CL_SetTheory_sigmaSet_pos] >>
  irule CL_SetTheory_mem_univ_of_tg_strict >>
  simp [sigma_pairs_strict] >>
  irule CL_IsTGUniverse_sigmaPairs_mem >>
  simp [CL_SetTheory_tg_isTGUniverse] >>
  `u <= MAX u v /\ v <= MAX u v` by simp [MAX_LE] >>
  `CL_SetTheory_Subset L (CL_SetTheory_tg L u) (CL_SetTheory_tg L (MAX u v))` by
    simp [CL_SetTheory_tg_mono] >>
  `CL_SetTheory_Subset L (CL_SetTheory_tg L v) (CL_SetTheory_tg L (MAX u v))` by
    simp [CL_SetTheory_tg_mono] >>
  fs [CL_SetTheory_Subset_def] >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.sigma_mem_univ  SetTheory_Derive_Sigma.lean:132 *)
Theorem CL_SetTheory_sigma_mem_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (v:num) (A:'V) (B:'V -> 'V).
       L.Mem A (CL_SetTheory_univ L u) ==>
       (!(x:'V). L.Mem x A ==> L.Mem (B x) (CL_SetTheory_univ L v)) ==>
       L.Mem (CL_SetTheory_sigmaSet L (MAX u v) A B) (CL_SetTheory_univ L (MAX u v)))
Proof
  rpt strip_tac >> irule CL_SetTheory_sigma_mem_univ_tg >>
  metis_tac [CL_SetTheory_mem_tg_of_mem_univ]
QED

(* Lean: ConLeche.SetTheory.Fib_sigmaSet  SetTheory_Derive_Sigma.lean:138 *)
Theorem CL_SetTheory_Fib_sigmaSet:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (A:'V) (B:'V -> 'V). CL_SetTheory_Fib L (w = 0) (CL_SetTheory_sigmaSet L w A B))
Proof
  rpt strip_tac >> Cases_on `w = 0` >>
  simp [CL_SetTheory_sigmaSet_def, CL_SetTheory_Fib_def,
        CL_SetTheory_truthVal_mem_univZero, sigma_pairs_strict]
QED
