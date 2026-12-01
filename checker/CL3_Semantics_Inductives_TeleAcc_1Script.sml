Theory CL3_Semantics_Inductives_TeleAcc_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CL_SetTheory_Derive_Tg_1 CLT_SetTheory_Derive_Tg
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CL_SetTheory_Derive_Pt_2 CL_SetTheory_Derive_Universe_1 CLT_Term_Syntax
  CLT_Semantics_Interp CL_SetTheory_Derive_Sep_1 CL3_Semantics_Inductives_HoleAcc_1
  CL3_Semantics_Inductives_HoleAcc_2 CL3_Semantics_Inductives_HoleAcc_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.guardU  Semantics_Inductives_TeleAcc.lean:44 *)
Definition CL_Semantics_guardU_def:
  (CL_Semantics_guardU : 'V CL_SetTheory_ops -> num -> 'V -> 'V) (L:'V CL_SetTheory_ops) (w:num) (SS:'V) =
    if CL_Semantics_SmallAt L w SS then SS else CL_SetTheory_empty L
End

(* Lean: ConLeche.Semantics.guardU_mem  Semantics_Inductives_TeleAcc.lean:48 *)
Theorem CL_Semantics_guardU_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num). w <> 0 ==> (!(SS:'V). L.Mem (CL_Semantics_guardU L w SS) (CL_SetTheory_tg L w)))
Proof
  rw [CL_Semantics_guardU_def, CL_Semantics_SmallAt_def, CL_SetTheory_empty_mem_tg] >> rw [CL_SetTheory_empty_mem_tg]
QED

(* Lean: ConLeche.Semantics.guardU_eq  Semantics_Inductives_TeleAcc.lean:54 *)
Theorem CL_Semantics_guardU_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(w:num) (SS:'V). CL_Semantics_SmallAt L w SS ==> CL_Semantics_guardU L w SS = SS)
Proof
  simp [CL_Semantics_guardU_def]
QED

Theorem tele_tag_image_mem[local]:
  !L w A tag. CL_SetTheory L ==> w <> 0 ==>
    L.Mem A (CL_SetTheory_tg L w) ==> L.Mem tag (CL_SetTheory_tg L w) ==>
    L.Mem (L.image (CL_SetTheory_kpair L tag) A) (CL_SetTheory_tg L w)
Proof
  rpt strip_tac >>
  `CL_IsTGUniverse L.Mem (CL_SetTheory_tg L w)` by simp [CL_SetTheory_tg_isTGUniverse] >>
  irule CL_IsTGUniverse_image_mem >> simp [] >> rpt strip_tac >>
  `L.Mem x (CL_SetTheory_tg L w)` by metis_tac [CL_IsTGUniverse_transitive] >>
  metis_tac [CL_IsTGUniverse_kpair_mem, CL_SetTheory_empty_mem_tg]
QED

(* Lean: ConLeche.Semantics.tagU  Semantics_Inductives_TeleAcc.lean:58 *)
Definition CL_Semantics_tagU_def:
  (CL_Semantics_tagU : 'V CL_SetTheory_ops -> 'V -> 'V -> 'V) (L:'V CL_SetTheory_ops) (X:'V) (Y:'V) =
    CL_SetTheory_binUnion L (L.image (CL_SetTheory_kpair L (CL_SetTheory_empty L)) X)
      (L.image (CL_SetTheory_kpair L (CL_SetTheory_unitSet L)) Y)
End

(* Lean: ConLeche.Semantics.tagU_mem  Semantics_Inductives_TeleAcc.lean:62 *)
Theorem CL_Semantics_tagU_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(X:'V) (Y:'V).
          L.Mem X (CL_SetTheory_tg L w) ==>
          L.Mem Y (CL_SetTheory_tg L w) ==>
          L.Mem (CL_Semantics_tagU L X Y) (CL_SetTheory_tg L w)))
Proof
  rpt strip_tac >>
  `CL_IsTGUniverse L.Mem (CL_SetTheory_tg L w)` by simp [CL_SetTheory_tg_isTGUniverse] >>
  `L.Mem (CL_SetTheory_unitSet L) (CL_SetTheory_tg L w)` by
    metis_tac [CL_IsTGUniverse_unitSet_mem, CL_SetTheory_empty_mem_tg] >>
  simp [CL_Semantics_tagU_def, CL_SetTheory_binUnion_def] >>
  irule CL_IsTGUniverse_sUnion_mem >> simp [] >>
  irule CL_IsTGUniverse_upair_mem >>
  simp [tele_tag_image_mem, CL_SetTheory_empty_mem_tg] >>
  qexists_tac `CL_SetTheory_empty L` >> simp [CL_SetTheory_empty_mem_tg]
QED

Theorem tele_mem_binUnion[local]:
  !L z x y. CL_SetTheory L ==>
    (L.Mem z (CL_SetTheory_binUnion L x y) <=> L.Mem z x \/ L.Mem z y)
Proof
  rw [CL_SetTheory_binUnion_def] >>
  qpat_x_assum `CL_SetTheory L` (strip_assume_tac o REWRITE_RULE [CL_SetTheory_def]) >>
  simp [] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.kpair_empty_mem_tagU  Semantics_Inductives_TeleAcc.lean:71 *)
Theorem CL_Semantics_kpair_empty_mem_tagU:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(X:'V) (Y:'V) (b:'V).
       L.Mem b X ==> L.Mem (CL_SetTheory_kpair L (CL_SetTheory_empty L) b) (CL_Semantics_tagU L X Y))
Proof
  rw [CL_Semantics_tagU_def, tele_mem_binUnion] >>
  disj1_tac >> fs [CL_SetTheory_def] >> qexists_tac `b` >> simp []
QED

(* Lean: ConLeche.Semantics.kpair_unit_mem_tagU  Semantics_Inductives_TeleAcc.lean:74 *)
Theorem CL_Semantics_kpair_unit_mem_tagU:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(X:'V) (Y:'V) (b:'V).
       L.Mem b Y ==> L.Mem (CL_SetTheory_kpair L (CL_SetTheory_unitSet L) b) (CL_Semantics_tagU L X Y))
Proof
  rw [CL_Semantics_tagU_def, tele_mem_binUnion] >>
  disj2_tac >> fs [CL_SetTheory_def] >> qexists_tac `b` >> simp []
QED

(* Lean: ConLeche.Semantics.teleBound  Semantics_Inductives_TeleAcc.lean:79 *)
Definition CL_Semantics_teleBound_def:
  (CL_Semantics_teleBound : 'V CL_SetTheory_ops -> num -> (num -> bool) -> (num -> (num -> 'V) -> 'V) -> num -> CL_Term_Term list -> (num -> 'V) -> 'V)
    (L:'V CL_SetTheory_ops)
    (w:num)
    (ord:num -> bool)
    (Af:num -> (num -> 'V) -> 'V)
    _
    []
    _ =
    CL_SetTheory_empty L /\
  (CL_Semantics_teleBound : 'V CL_SetTheory_ops -> num -> (num -> bool) -> (num -> (num -> 'V) -> 'V) -> num -> CL_Term_Term list -> (num -> 'V) -> 'V)
    (L:'V CL_SetTheory_ops)
    (w:num)
    (ord:num -> bool)
    (Af:num -> (num -> 'V) -> 'V)
    (l:num)
    ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list))
    (tau:num -> 'V) =
    CL_Semantics_tagU L (CL_Semantics_guardU L w (Af l tau))
      (if ord l then
         L.sUnion
           (L.image (\(a:'V). CL_Semantics_teleBound L w ord Af (l + 1) Fs (CL_Semantics_cons a tau))
              (CL_Semantics_guardU L w (CL_Semantics_interp L tau FF)))
       else
         CL_Semantics_teleBound L w ord Af (l + 1) Fs (CL_Semantics_cons (CL_SetTheory_empty L) tau))
End

(* Lean: ConLeche.Semantics.teleBound_mem  Semantics_Inductives_TeleAcc.lean:89 *)
Theorem CL_Semantics_teleBound_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(ord:num -> bool) (Af:num -> (num -> 'V) -> 'V) (Fs:CL_Term_Term list) (l:num) (tau:num -> 'V).
          L.Mem (CL_Semantics_teleBound L w ord Af l Fs tau) (CL_SetTheory_tg L w)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qx_genl_tac [`ord`, `Af`] >>
  `CL_IsTGUniverse L.Mem (CL_SetTheory_tg L w)` by simp [CL_SetTheory_tg_isTGUniverse] >>
  Induct_on `Fs` >> simp [CL_Semantics_teleBound_def, CL_SetTheory_empty_mem_tg] >>
  rpt strip_tac >> irule CL_Semantics_tagU_mem >> simp [CL_Semantics_guardU_mem] >>
  rw [] >> irule CL_IsTGUniverse_famUnion_mem >> simp [CL_Semantics_guardU_mem]
QED

Theorem tele_step_arith[local]:
  !l k i:num.
    l + 1 - 1 = l /\
    (SUC i < l + 1 <=> i < l) /\
    l + 1 - 1 - SUC i = l - 1 - i /\
    (l + 1 + k <= SUC i <=> l + k <= i) /\
    ~(l + 1 + k <= 0) /\
    SUC i - (l + 1) = i - l
Proof
  numLib.DECIDE_TAC
QED

(* Lean: ConLeche.Semantics.TAgr  Semantics_Inductives_TeleAcc.lean:100 *)
Definition CL_Semantics_TAgr_def:
  (CL_Semantics_TAgr : num -> (num -> bool) -> num -> (num -> 'V) -> (num -> 'V) -> bool) (k:num)
    (ord:num -> bool)
    (l:num)
    (tau:num -> 'V)
    (tau':num -> 'V) <=>
    !(i:num). (i < l ==> ord (l - 1 - i) ==> tau i = tau' i) /\ (l + k <= i ==> tau i = tau' i)
End

(* Lean: ConLeche.Semantics.TAgr.cons_same  Semantics_Inductives_TeleAcc.lean:107 *)
Theorem CL_Semantics_TAgr_cons_same:
  !(k:num) (ord:num -> bool) (l:num) (tau:num -> 'V) (tau':num -> 'V).
    CL_Semantics_TAgr k ord l tau tau' ==>
    (!(a:'V). CL_Semantics_TAgr k ord (l + 1) (CL_Semantics_cons a tau) (CL_Semantics_cons a tau'))
Proof
  rewrite_tac [CL_Semantics_TAgr_def] >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> rpt (disch_tac >> rpt gen_tac) >>
  Cases_on `i` >> simp [CL_Semantics_cons_def, tele_step_arith] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.TAgr.cons_nonord  Semantics_Inductives_TeleAcc.lean:118 *)
Theorem CL_Semantics_TAgr_cons_nonord:
  !(k:num) (ord:num -> bool) (l:num) (tau:num -> 'V) (tau':num -> 'V).
    CL_Semantics_TAgr k ord l tau tau' ==>
    ~ord l ==>
    (!(a:'V) (b:'V). CL_Semantics_TAgr k ord (l + 1) (CL_Semantics_cons a tau) (CL_Semantics_cons b tau'))
Proof
  rewrite_tac [CL_Semantics_TAgr_def] >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> rpt (disch_tac >> rpt gen_tac) >>
  Cases_on `i` >> simp [CL_Semantics_cons_def, tele_step_arith] >> metis_tac []
QED

Theorem tele_bound_congr[local]:
  !(L:'V CL_SetTheory_ops) w ord Af agr.
    (!l tau tau' a b. agr l tau tau' ==> (a = b \/ ~ord l) ==>
      agr (l + 1) (CL_Semantics_cons a tau) (CL_Semantics_cons b tau')) ==>
    (!l tau tau'. agr l tau tau' ==> Af l tau = Af l tau') ==>
    !Fs l.
      (!i FF. oEL i Fs = SOME FF ==> ord (l + i) ==>
        !tau tau'. agr (l + i) tau tau' ==>
          CL_Semantics_interp L tau FF = CL_Semantics_interp L tau' FF) ==>
      !tau tau'. agr l tau tau' ==>
        CL_Semantics_teleBound L w ord Af l Fs tau = CL_Semantics_teleBound L w ord Af l Fs tau'
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  Induct_on `Fs` >- simp [CL_Semantics_teleBound_def] >>
  rpt strip_tac >>
  `!i FF. oEL i Fs = SOME FF ==> ord (l + 1 + i) ==>
     !x y. agr (l + 1 + i) x y ==> CL_Semantics_interp L x FF = CL_Semantics_interp L y FF` by
    (rpt gen_tac >>
     qpat_x_assum `!i FF. oEL i (_::_) = SOME FF ==> _`
       (mp_tac o Q.SPECL [`SUC i`, `FF`]) >>
     `l + SUC i = l + 1 + i` by numLib.DECIDE_TAC >>
     asm_simp_tac bool_ss [oEL_def, numTheory.NOT_SUC, SUC_SUB1]) >>
  `Af l tau = Af l tau'` by metis_tac [] >>
  simp [CL_Semantics_teleBound_def] >> Cases_on `ord l` >> simp []
  >- (`CL_Semantics_interp L tau h = CL_Semantics_interp L tau' h` by
       (qpat_x_assum `!i FF. oEL i (_::_) = SOME FF ==> _`
          (mp_tac o Q.SPECL [`0`, `h`]) >> simp [oEL_def]) >>
      `!a. CL_Semantics_teleBound L w ord Af (l + 1) Fs (CL_Semantics_cons a tau) =
           CL_Semantics_teleBound L w ord Af (l + 1) Fs (CL_Semantics_cons a tau')` by
        (gen_tac >> first_x_assum (qspecl_then [`l + 1`] irule) >> metis_tac []) >>
      simp [] >> AP_TERM_TAC >> AP_TERM_TAC >>
      AP_THM_TAC >> AP_TERM_TAC >> simp [FUN_EQ_THM]) >>
  `CL_Semantics_teleBound L w ord Af (l + 1) Fs (CL_Semantics_cons (CL_SetTheory_empty L) tau) =
   CL_Semantics_teleBound L w ord Af (l + 1) Fs (CL_Semantics_cons (CL_SetTheory_empty L) tau')` by
    (first_x_assum (qspecl_then [`l + 1`] irule) >> metis_tac []) >> simp []
QED

(* Lean: ConLeche.Semantics.teleBound_agr  Semantics_Inductives_TeleAcc.lean:131 *)
Theorem CL_Semantics_teleBound_agr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (ord:num -> bool) (Af:num -> (num -> 'V) -> 'V).
       (!(l:num) (tau:num -> 'V) (tau':num -> 'V).
          CL_Semantics_TAgr k ord l tau tau' ==> Af l tau = Af l tau') ==>
       (!(Fs:CL_Term_Term list) (l:num).
          (!(i:num) (FF:CL_Term_Term).
             oEL i Fs = SOME FF ==>
             ord (l + i) ==>
             (!(tau:num -> 'V) (tau':num -> 'V).
                CL_Semantics_TAgr k ord (l + i) tau tau' ==>
                CL_Semantics_interp L tau FF = CL_Semantics_interp L tau' FF)) ==>
          (!(tau:num -> 'V) (tau':num -> 'V).
             CL_Semantics_TAgr k ord l tau tau' ==>
             CL_Semantics_teleBound L w ord Af l Fs tau = CL_Semantics_teleBound L w ord Af l Fs tau')))
Proof
  gen_tac >> strip_tac >> qx_genl_tac [`w`, `k`, `ord`, `Af`] >>
  match_mp_tac tele_bound_congr >>
  metis_tac [CL_Semantics_TAgr_cons_same, CL_Semantics_TAgr_cons_nonord]
QED

(* Lean: ConLeche.Semantics.TAgrM  Semantics_Inductives_TeleAcc.lean:161 *)
Definition CL_Semantics_TAgrM_def:
  (CL_Semantics_TAgrM : num -> (num -> bool) -> (num -> bool) -> num -> (num -> 'V) -> (num -> 'V) -> bool)
    (k:num)
    (M0:num -> bool)
    (ord:num -> bool)
    (l:num)
    (tau:num -> 'V)
    (tau':num -> 'V) <=>
    !(i:num).
      (i < l ==> ord (l - 1 - i) ==> tau i = tau' i) /\ (l + k <= i ==> M0 (i - l) ==> tau i = tau' i)
End

(* Lean: ConLeche.Semantics.TAgr.toM  Semantics_Inductives_TeleAcc.lean:169 *)
Theorem CL_Semantics_TAgr_toM:
  !(k:num) (ord:num -> bool) (l:num) (tau:num -> 'V) (tau':num -> 'V).
    CL_Semantics_TAgr k ord l tau tau' ==> (!(M0:num -> bool). CL_Semantics_TAgrM k M0 ord l tau tau')
Proof
  simp [CL_Semantics_TAgr_def, CL_Semantics_TAgrM_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.TAgrM.cons_same  Semantics_Inductives_TeleAcc.lean:174 *)
Theorem CL_Semantics_TAgrM_cons_same:
  !(k:num) (M0:num -> bool) (ord:num -> bool) (l:num) (tau:num -> 'V) (tau':num -> 'V).
    CL_Semantics_TAgrM k M0 ord l tau tau' ==>
    (!(a:'V). CL_Semantics_TAgrM k M0 ord (l + 1) (CL_Semantics_cons a tau) (CL_Semantics_cons a tau'))
Proof
  rewrite_tac [CL_Semantics_TAgrM_def] >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> rpt (disch_tac >> rpt gen_tac) >>
  Cases_on `i` >> simp [CL_Semantics_cons_def, tele_step_arith] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.TAgrM.cons_nonord  Semantics_Inductives_TeleAcc.lean:186 *)
Theorem CL_Semantics_TAgrM_cons_nonord:
  !(k:num) (M0:num -> bool) (ord:num -> bool) (l:num) (tau:num -> 'V) (tau':num -> 'V).
    CL_Semantics_TAgrM k M0 ord l tau tau' ==>
    ~ord l ==>
    (!(a:'V) (b:'V).
       CL_Semantics_TAgrM k M0 ord (l + 1) (CL_Semantics_cons a tau) (CL_Semantics_cons b tau'))
Proof
  rewrite_tac [CL_Semantics_TAgrM_def] >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> rpt (disch_tac >> rpt gen_tac) >>
  Cases_on `i` >> simp [CL_Semantics_cons_def, tele_step_arith] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.teleBound_agrM  Semantics_Inductives_TeleAcc.lean:200 *)
Theorem CL_Semantics_teleBound_agrM:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (M0:num -> bool) (ord:num -> bool) (Af:num -> (num -> 'V) -> 'V).
       (!(l:num) (tau:num -> 'V) (tau':num -> 'V).
          CL_Semantics_TAgrM k M0 ord l tau tau' ==> Af l tau = Af l tau') ==>
       (!(Fs:CL_Term_Term list) (l:num).
          (!(i:num) (FF:CL_Term_Term).
             oEL i Fs = SOME FF ==>
             ord (l + i) ==>
             (!(tau:num -> 'V) (tau':num -> 'V).
                CL_Semantics_TAgrM k M0 ord (l + i) tau tau' ==>
                CL_Semantics_interp L tau FF = CL_Semantics_interp L tau' FF)) ==>
          (!(tau:num -> 'V) (tau':num -> 'V).
             CL_Semantics_TAgrM k M0 ord l tau tau' ==>
             CL_Semantics_teleBound L w ord Af l Fs tau = CL_Semantics_teleBound L w ord Af l Fs tau')))
Proof
  gen_tac >> strip_tac >> qx_genl_tac [`w`, `k`, `M0`, `ord`, `Af`] >>
  match_mp_tac tele_bound_congr >>
  metis_tac [CL_Semantics_TAgrM_cons_same, CL_Semantics_TAgrM_cons_nonord]
QED
