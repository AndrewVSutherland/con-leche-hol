Theory CL3_SetTheory_Derive_Quot_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Quot CL_SetTheory_Derive_Sep_1 CLT_SetTheory_Core CLT_SetTheory_Derive_Pt
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Pair CL_SetTheory_Derive_Pair_1 CLT_SetTheory_Derive_Univ
  CL_SetTheory_Derive_Pt_2 CL_SetTheory_Derive_Univ_1 CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_TypeU
  CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Universe_1 CL_SetTheory_Derive_Tg_1 CLT_SetTheory_Derive_Tg
  CL3_SetTheory_Derive_TypeU_1 CL3_SetTheory_Derive_TypeU_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem quot_ext[local]:
  CL_SetTheory L /\ (!z. L.Mem z x <=> L.Mem z y) ==> x = y
Proof
  metis_tac [CL_SetTheory_def]
QED

Theorem quot_mem_image[local]:
  !L f A z. CL_SetTheory L ==>
    (L.Mem z (L.image f A) <=> ?w. L.Mem w A /\ z = f w)
Proof
  simp [CL_SetTheory_def]
QED

(* Lean: ConLeche.SetTheory.mem_qclass  SetTheory_Derive_Quot.lean:47 *)
Theorem CL_SetTheory_mem_qclass:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (R:'V) (a:'V) (b:'V).
       L.Mem b (CL_SetTheory_qclass L A R a) <=> L.Mem b A /\ CL_SetTheory_QuotRel L A R a b)
Proof
  simp [CL_SetTheory_qclass_def, CL_SetTheory_mem_sep]
QED

(* Lean: ConLeche.SetTheory.self_mem_qclass  SetTheory_Derive_Quot.lean:50 *)
Theorem CL_SetTheory_self_mem_qclass:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(A:'V) (R:'V) (a:'V). L.Mem a A ==> L.Mem a (CL_SetTheory_qclass L A R a))
Proof
  simp [CL_SetTheory_mem_qclass, CL_SetTheory_QuotRel_refl]
QED

(* Lean: ConLeche.SetTheory.qclass_eq_of_rel  SetTheory_Derive_Quot.lean:53 *)
Theorem CL_SetTheory_qclass_eq_of_rel:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (R:'V) (a:'V) (b:'V).
       CL_SetTheory_QuotRel L A R a b ==> CL_SetTheory_qclass L A R a = CL_SetTheory_qclass L A R b)
Proof
  rpt strip_tac >> irule quot_ext >> qexists_tac `L` >>
  simp [CL_SetTheory_mem_qclass] >>
  metis_tac [CL_SetTheory_QuotRel_symm, CL_SetTheory_QuotRel_trans]
QED

(* Lean: ConLeche.SetTheory.rel_of_qclass_eq  SetTheory_Derive_Quot.lean:60 *)
Theorem CL_SetTheory_rel_of_qclass_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (R:'V) (a:'V) (b:'V).
       L.Mem a A ==>
       L.Mem b A ==>
       CL_SetTheory_qclass L A R a = CL_SetTheory_qclass L A R b ==>
       CL_SetTheory_QuotRel L A R a b)
Proof
  rpt strip_tac >>
  `L.Mem a (CL_SetTheory_qclass L A R a)` by metis_tac [CL_SetTheory_self_mem_qclass] >>
  `L.Mem a (CL_SetTheory_qclass L A R b)` by metis_tac [] >>
  metis_tac [CL_SetTheory_mem_qclass, CL_SetTheory_QuotRel_symm]
QED

(* Lean: ConLeche.SetTheory.quotClass_mem  SetTheory_Derive_Quot.lean:76 *)
Theorem CL_SetTheory_quotClass_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (A:'V) (R:'V) (a:'V).
       L.Mem a A ==> L.Mem (CL_SetTheory_quotClass L u A R a) (CL_SetTheory_quotSet L u A R))
Proof
  rpt strip_tac >> Cases_on `u = 0` >>
  fs [CL_SetTheory_quotClass_def, CL_SetTheory_quotSet_def, quot_mem_image] >>
  metis_tac []
QED

(* Lean: ConLeche.SetTheory.quotClass_surj  SetTheory_Derive_Quot.lean:83 *)
Theorem CL_SetTheory_quotClass_surj:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (A:'V) (R:'V) (q:'V).
       L.Mem q (CL_SetTheory_quotSet L u A R) ==>
       (?(a:'V). L.Mem a A /\ q = CL_SetTheory_quotClass L u A R a))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  `CL_SetTheory_quotSet L u A R = L.image (\a. CL_SetTheory_quotClass L u A R a) A`
    by (Cases_on `u = 0` >> simp [CL_SetTheory_quotSet_def, CL_SetTheory_quotClass_def]) >>
  pop_assum (fn th => simp [th, quot_mem_image])
QED

Theorem quot_tagged_class_transfer[local]:
  CL_SetTheory L /\ L.Mem a A' /\
  CL_SetTheory_kpair L (CL_SetTheory_empty L) (CL_SetTheory_qclass L A' R' a) =
  CL_SetTheory_kpair L (CL_SetTheory_empty L) (CL_SetTheory_qclass L A R b) ==>
  L.Mem a A /\
  CL_SetTheory_kpair L (CL_SetTheory_empty L) (CL_SetTheory_qclass L A' R' a) =
  CL_SetTheory_kpair L (CL_SetTheory_empty L) (CL_SetTheory_qclass L A R a)
Proof
  rpt strip_tac >>
  `CL_SetTheory_qclass L A' R' a = CL_SetTheory_qclass L A R b`
    by metis_tac [CL_SetTheory_kpair_inj] >>
  `L.Mem a (CL_SetTheory_qclass L A R b)` by
    metis_tac [CL_SetTheory_self_mem_qclass] >>
  `L.Mem a A /\ CL_SetTheory_QuotRel L A R b a` by
    metis_tac [CL_SetTheory_mem_qclass] >>
  metis_tac [CL_SetTheory_qclass_eq_of_rel]
QED

(* Lean: ConLeche.SetTheory.quotClass_of_mem_quotSet  SetTheory_Derive_Quot.lean:95 *)
Theorem CL_SetTheory_quotClass_of_mem_quotSet:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (Aset:'V) (R:'V) (A':'V) (R':'V) (a:'V).
       L.Mem Aset (CL_SetTheory_univ L u) ==>
       L.Mem A' (CL_SetTheory_univ L u) ==>
       L.Mem a A' ==>
       L.Mem (CL_SetTheory_quotClass L u A' R' a) (CL_SetTheory_quotSet L u Aset R) ==>
       L.Mem a Aset /\ CL_SetTheory_quotClass L u A' R' a = CL_SetTheory_quotClass L u Aset R a)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `?b. L.Mem b Aset /\
       CL_SetTheory_quotClass L u A' R' a = CL_SetTheory_quotClass L u Aset R b`
    by metis_tac [CL_SetTheory_quotClass_surj] >>
  Cases_on `u = 0`
  >- (gvs [CL_SetTheory_quotClass_def, CL_SetTheory_univ_zero] >>
      metis_tac [CL_SetTheory_eq_pt_of_mem_univZero]) >>
  gvs [CL_SetTheory_quotClass_def] >> metis_tac [quot_tagged_class_transfer]
QED

(* Lean: ConLeche.SetTheory.quotClass_of_mem_quotSet_pos  SetTheory_Derive_Quot.lean:122 *)
Theorem CL_SetTheory_quotClass_of_mem_quotSet_pos:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (u':num).
       u <> 0 ==>
       u' <> 0 ==>
       (!(Aset:'V) (R:'V) (A':'V) (R':'V) (a:'V).
          L.Mem a A' ==>
          L.Mem (CL_SetTheory_quotClass L u' A' R' a) (CL_SetTheory_quotSet L u Aset R) ==>
          L.Mem a Aset /\ CL_SetTheory_quotClass L u' A' R' a = CL_SetTheory_quotClass L u Aset R a))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `?b. L.Mem b Aset /\
       CL_SetTheory_quotClass L u' A' R' a = CL_SetTheory_quotClass L u Aset R b`
    by metis_tac [CL_SetTheory_quotClass_surj] >>
  gvs [CL_SetTheory_quotClass_def] >> metis_tac [quot_tagged_class_transfer]
QED

(* Lean: ConLeche.SetTheory.quotSound  SetTheory_Derive_Quot.lean:142 *)
Theorem CL_SetTheory_quotSound:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (A:'V) (R:'V) (a:'V) (b:'V) (w:'V).
       L.Mem a A ==>
       L.Mem b A ==>
       L.Mem w (CL_SetTheory_app L (CL_SetTheory_app L R a) b) ==>
       CL_SetTheory_quotClass L u A R a = CL_SetTheory_quotClass L u A R b)
Proof
  rpt strip_tac >> simp [CL_SetTheory_quotClass_def] >>
  metis_tac [CL_SetTheory_QuotRel_base, CL_SetTheory_qclass_eq_of_rel]
QED

(* Lean: ConLeche.SetTheory.qrep_spec  SetTheory_Derive_Quot.lean:154 *)
Theorem CL_SetTheory_qrep_spec:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (A:'V) (R:'V) (q:'V).
       L.Mem q (CL_SetTheory_quotSet L u A R) ==>
       L.Mem (CL_SetTheory_qrep L u A R q) A /\
       q = CL_SetTheory_quotClass L u A R (CL_SetTheory_qrep L u A R q))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `?a. L.Mem a A /\ q = CL_SetTheory_quotClass L u A R a`
    suffices_by (disch_then (fn th => simp [CL_SetTheory_qrep_def, th, SELECT_RULE th])) >>
  metis_tac [CL_SetTheory_quotClass_surj]
QED

(* Lean: ConLeche.SetTheory.app_eq_of_rel  SetTheory_Derive_Quot.lean:160 *)
Theorem CL_SetTheory_app_eq_of_rel:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (R:'V) (f:'V) (a:'V) (b:'V).
       (!(a':'V) (b':'V).
          L.Mem a' A ==>
          L.Mem b' A ==>
          (?(w:'V). L.Mem w (CL_SetTheory_app L (CL_SetTheory_app L R a') b')) ==>
          CL_SetTheory_app L f a' = CL_SetTheory_app L f b') ==>
       CL_SetTheory_QuotRel L A R a b ==>
       CL_SetTheory_app L f a = CL_SetTheory_app L f b)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_tac >> qid_spec_tac `b` >> qid_spec_tac `a` >>
  ho_match_mp_tac CL_SetTheory_QuotRel_ind >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.app_eq_of_quotClass_eq  SetTheory_Derive_Quot.lean:172 *)
Theorem CL_SetTheory_app_eq_of_quotClass_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (A:'V) (R:'V) (f:'V) (a:'V) (b:'V).
       L.Mem A (CL_SetTheory_univ L u) ==>
       L.Mem a A ==>
       L.Mem b A ==>
       (!(a':'V) (b':'V).
          L.Mem a' A ==>
          L.Mem b' A ==>
          (?(w:'V). L.Mem w (CL_SetTheory_app L (CL_SetTheory_app L R a') b')) ==>
          CL_SetTheory_app L f a' = CL_SetTheory_app L f b') ==>
       CL_SetTheory_quotClass L u A R a = CL_SetTheory_quotClass L u A R b ==>
       CL_SetTheory_app L f a = CL_SetTheory_app L f b)
Proof
  rpt (gen_tac ORELSE disch_tac) >> Cases_on `u = 0`
  >- (gvs [CL_SetTheory_univ_zero] >>
      `a = CL_SetTheory_pt L` by metis_tac [CL_SetTheory_eq_pt_of_mem_univZero] >>
      `b = CL_SetTheory_pt L` by metis_tac [CL_SetTheory_eq_pt_of_mem_univZero] >>
      simp []) >>
  fs [CL_SetTheory_quotClass_def] >>
  `CL_SetTheory_qclass L A R a = CL_SetTheory_qclass L A R b`
    by metis_tac [CL_SetTheory_kpair_inj] >>
  `CL_SetTheory_QuotRel L A R a b` by metis_tac [CL_SetTheory_rel_of_qclass_eq] >>
  qpat_x_assum `CL_SetTheory L` (fn th =>
    mp_tac (Q.SPECL [`A`,`R`,`f`,`a`,`b`] (MATCH_MP CL_SetTheory_app_eq_of_rel th))) >>
  simp []
QED

(* Lean: ConLeche.SetTheory.strict_quotSet  SetTheory_Derive_Quot.lean:200 *)
Theorem CL_SetTheory_strict_quotSet:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num). u <> 0 ==> (!(A:'V) (R:'V). CL_SetTheory_Strict L (CL_SetTheory_quotSet L u A R)))
Proof
  rpt strip_tac >>
  `!z. L.Mem z (CL_SetTheory_quotSet L u A R) ==>
       ?a b. z = CL_SetTheory_kpair L a b`
    by (simp [CL_SetTheory_quotSet_def, quot_mem_image] >> metis_tac []) >>
  simp [CL_SetTheory_Strict_def] >>
  metis_tac [CL_SetTheory_ptTag_mem_pt, CL_SetTheory_ptTag_ne_kpair,
             CL_SetTheory_pt_ne_kpair]
QED

(* Lean: ConLeche.SetTheory.quotSet_mem_univ  SetTheory_Derive_Quot.lean:209 *)
Theorem CL_SetTheory_quotSet_mem_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (A:'V) (R:'V).
       L.Mem A (CL_SetTheory_univ L u) ==> L.Mem (CL_SetTheory_quotSet L u A R) (CL_SetTheory_univ L u))
Proof
  rpt strip_tac >> Cases_on `u = 0`
  >- (fs [CL_SetTheory_univ_zero, CL_SetTheory_quotSet_def,
          CL_SetTheory_mem_univZero, CL_SetTheory_Subset_def, quot_mem_image,
          CL_SetTheory_pt_mem_unitSet] >> metis_tac [CL_SetTheory_pt_mem_unitSet]) >>
  irule CL_SetTheory_mem_univ_of_tg_strict >>
  simp [CL_SetTheory_strict_quotSet] >>
  `L.Mem A (CL_SetTheory_tg L u)` by metis_tac [CL_SetTheory_mem_tg_of_mem_univ] >>
  `CL_IsTGUniverse L.Mem (CL_SetTheory_tg L u)` by metis_tac [CL_SetTheory_tg_isTGUniverse] >>
  fs [CL_SetTheory_quotSet_def] >>
  irule CL_IsTGUniverse_image_mem >> simp [] >>
  rpt strip_tac >>
  `L.Mem (CL_SetTheory_empty L) (CL_SetTheory_tg L u)` by
    metis_tac [CL_IsTGUniverse_empty_mem] >>
  `CL_SetTheory_Subset L (CL_SetTheory_qclass L A R x) A` by
    simp [CL_SetTheory_Subset_def, CL_SetTheory_mem_qclass] >>
  `L.Mem (CL_SetTheory_qclass L A R x) (CL_SetTheory_tg L u)` by
    metis_tac [CL_IsTGUniverse_mem_of_subset_mem] >>
  metis_tac [CL_IsTGUniverse_kpair_mem]
QED
