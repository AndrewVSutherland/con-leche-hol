Theory CL3_SetModel_TaggedSum_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Omega CLT_SetTheory_Derive_Sigma
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Univ CL_SetTheory_Derive_Pt_2 CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Derive_TypeU CL_SetTheory_Derive_TypeU_1 CL3_SetTheory_Derive_Omega_1
  CL3_SetTheory_Derive_Omega_2 CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2
  CL3_SetTheory_Derive_Univ_1 CL3_SetTheory_Derive_TypeU_1 CL3_SetTheory_Derive_TypeU_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());
fun tagged_set_law th tt = first_assum (fn h => tt (MATCH_MP th h));

(* Lean: ConLeche.SetTheory.Tower.natFibre  SetModel_TaggedSum.lean:42 *)
Definition CL_SetTheory_Tower_natFibre_def:
  (CL_SetTheory_Tower_natFibre : 'V CL_SetTheory_ops -> (num -> 'V) -> 'V -> 'V) (L:'V CL_SetTheory_ops)
    (f:num -> 'V)
    (k:'V) =
    if ?(i:num). k = CL_SetTheory_vnat L i then
      f (@(x:num). k = CL_SetTheory_vnat L x)
    else
      CL_SetTheory_empty L
End

(* Lean: ConLeche.SetTheory.Tower.natFibre_vnat  SetModel_TaggedSum.lean:47 *)
Theorem CL_SetTheory_Tower_natFibre_vnat:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(f:num -> 'V) (i:num). CL_SetTheory_Tower_natFibre L f (CL_SetTheory_vnat L i) = f i)
Proof
  rpt strip_tac >>
  `(@x. CL_SetTheory_vnat L i = CL_SetTheory_vnat L x) = i` by
    (SELECT_ELIM_TAC >> metis_tac [CL_SetTheory_vnat_inj]) >>
  simp [CL_SetTheory_Tower_natFibre_def] >> IF_CASES_TAC >> fs [] >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.Tower.natFibre_of_mem  SetModel_TaggedSum.lean:53 *)
Theorem CL_SetTheory_Tower_natFibre_of_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(f:num -> 'V) (k:'V).
       L.Mem k (CL_SetTheory_omega L) ==>
       (?(i:num). k = CL_SetTheory_vnat L i /\ CL_SetTheory_Tower_natFibre L f k = f i))
Proof
  rpt strip_tac >>
  drule_then (qspec_then `k` (mp_tac o iffLR)) CL_SetTheory_mem_omega_iff >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `i` SUBST_ALL_TAC) >>
  qexists_tac `i` >>
  simp [CL_SetTheory_Tower_natFibre_vnat]
QED

(* Lean: ConLeche.SetTheory.Tower.sumSet  SetModel_TaggedSum.lean:60 *)
Definition CL_SetTheory_Tower_sumSet_def:
  (CL_SetTheory_Tower_sumSet : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> 'V) (L:'V CL_SetTheory_ops)
    (w:num)
    (f:num -> 'V) =
    CL_SetTheory_sigmaSet L w (CL_SetTheory_omega L) (CL_SetTheory_Tower_natFibre L f)
End

(* Lean: ConLeche.SetTheory.Tower.inj  SetModel_TaggedSum.lean:64 *)
Definition CL_SetTheory_Tower_inj_def:
  (CL_SetTheory_Tower_inj : 'V CL_SetTheory_ops -> num -> 'V -> 'V) (L:'V CL_SetTheory_ops) (i:num) (a:'V) =
    CL_SetTheory_spair L (CL_SetTheory_vnat L i) a
End

(* Lean: ConLeche.SetTheory.Tower.inj_mem  SetModel_TaggedSum.lean:69 *)
Theorem CL_SetTheory_Tower_inj_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(f:num -> 'V) (i:num) (a:'V).
          L.Mem a (f i) ==> L.Mem (CL_SetTheory_Tower_inj L i a) (CL_SetTheory_Tower_sumSet L w f)))
Proof
  rpt strip_tac >>
  simp [CL_SetTheory_Tower_inj_def, CL_SetTheory_Tower_sumSet_def] >>
  irule CL_SetTheory_spair_mem >>
  simp [CL_SetTheory_vnat_mem_omega, CL_SetTheory_Tower_natFibre_vnat]
QED

(* Lean: ConLeche.SetTheory.Tower.pt_mem_sumSet_zero  SetModel_TaggedSum.lean:78 *)
Theorem CL_SetTheory_Tower_pt_mem_sumSet_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(f:num -> 'V) (i:num) (a:'V).
       L.Mem a (f i) ==> L.Mem (CL_SetTheory_pt L) (CL_SetTheory_Tower_sumSet L 0 f))
Proof
  rpt strip_tac >>
  simp [CL_SetTheory_Tower_sumSet_def] >>
  irule CL_SetTheory_pt_mem_sigma >>
  simp [] >>
  qexistsl_tac [`CL_SetTheory_vnat L i`, `a`] >>
  simp [CL_SetTheory_vnat_mem_omega, CL_SetTheory_Tower_natFibre_vnat]
QED

(* Lean: ConLeche.SetTheory.Tower.sumSet_elim  SetModel_TaggedSum.lean:86 *)
Theorem CL_SetTheory_Tower_sumSet_elim:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(f:num -> 'V) (x:'V).
          L.Mem x (CL_SetTheory_Tower_sumSet L w f) ==>
          (?(i:num) (a:'V). L.Mem a (f i) /\ x = CL_SetTheory_Tower_inj L i a)))
Proof
  rpt strip_tac >>
  fs [CL_SetTheory_Tower_sumSet_def] >>
  tagged_set_law CL_SetTheory_mem_sigma_elim
    (qspecl_then [`w`, `CL_SetTheory_omega L`, `CL_SetTheory_Tower_natFibre L f`, `x`] mp_tac) >>
  simp [] >>
  rpt strip_tac >>
  tagged_set_law CL_SetTheory_Tower_natFibre_of_mem
    (qspecl_then [`f`, `a`] mp_tac) >>
  simp [] >>
  rpt strip_tac >>
  metis_tac [CL_SetTheory_Tower_inj_def]
QED

(* Lean: ConLeche.SetTheory.Tower.sumSet_zero_elim  SetModel_TaggedSum.lean:96 *)
Theorem CL_SetTheory_Tower_sumSet_zero_elim:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(f:num -> 'V) (x:'V).
       L.Mem x (CL_SetTheory_Tower_sumSet L 0 f) ==>
       x = CL_SetTheory_pt L /\ (?(i:num) (a:'V). L.Mem a (f i)))
Proof
  rpt strip_tac >>
  fs [CL_SetTheory_Tower_sumSet_def] >>
  tagged_set_law CL_SetTheory_mem_sigma_elim
    (qspecl_then [`0`, `CL_SetTheory_omega L`, `CL_SetTheory_Tower_natFibre L f`, `x`] mp_tac) >>
  simp [] >>
  rpt strip_tac >>
  tagged_set_law CL_SetTheory_Tower_natFibre_of_mem
    (qspecl_then [`f`, `a`] mp_tac) >>
  simp [] >>
  metis_tac []
QED

(* Lean: ConLeche.SetTheory.Tower.inj_inj  SetModel_TaggedSum.lean:106 *)
Theorem CL_SetTheory_Tower_inj_inj:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(i:num) (j:num) (a:'V) (b:'V).
       CL_SetTheory_Tower_inj L i a = CL_SetTheory_Tower_inj L j b ==> i = j /\ a = b)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  rewrite_tac [CL_SetTheory_Tower_inj_def] >> disch_tac >>
  conj_tac
  >- (tagged_set_law CL_SetTheory_vnat_inj (qspecl_then [`i`, `j`] match_mp_tac) >>
      qpat_x_assum `CL_SetTheory_spair L _ _ = _`
        (mp_tac o AP_TERM ``CL_SetTheory_sfst (L : 'V CL_SetTheory_ops)``) >>
      simp [CL_SetTheory_sfst_spair]) >>
  qpat_x_assum `CL_SetTheory_spair L _ _ = _`
    (mp_tac o AP_TERM ``CL_SetTheory_ssnd (L : 'V CL_SetTheory_ops)``) >>
  simp [CL_SetTheory_ssnd_spair]
QED

(* Lean: ConLeche.SetTheory.Tower.sumSet_mem_univ  SetModel_TaggedSum.lean:116 *)
Theorem CL_SetTheory_Tower_sumSet_mem_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(f:num -> 'V).
          (!(i:num). L.Mem (f i) (CL_SetTheory_univ L w)) ==>
          L.Mem (CL_SetTheory_Tower_sumSet L w f) (CL_SetTheory_univ L w)))
Proof
  rpt strip_tac >>
  `L.Mem (CL_SetTheory_omega L) (CL_SetTheory_univ L w)` by
    (Cases_on `w` >> fs [ADD1, CL_SetTheory_omega_mem_univ_succ]) >>
  `!k. L.Mem k (CL_SetTheory_omega L) ==>
       L.Mem (CL_SetTheory_Tower_natFibre L f k) (CL_SetTheory_univ L w)` by
    metis_tac [CL_SetTheory_Tower_natFibre_of_mem] >>
  rw [CL_SetTheory_Tower_sumSet_def] >>
  tagged_set_law CL_SetTheory_sigma_mem_univ
    (qspecl_then [`w`, `w`, `CL_SetTheory_omega L`, `CL_SetTheory_Tower_natFibre L f`] mp_tac) >>
  simp [MAX_DEF]
QED

(* Lean: ConLeche.SetTheory.Tower.sumSet_zero_mem_univZero  SetModel_TaggedSum.lean:128 *)
Theorem CL_SetTheory_Tower_sumSet_zero_mem_univZero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(f:num -> 'V). L.Mem (CL_SetTheory_Tower_sumSet L 0 f) (CL_SetTheory_univZero L))
Proof
  rw [CL_SetTheory_Tower_sumSet_def, CL_SetTheory_sigmaSet_zero] >>
  irule CL_SetTheory_truthVal_mem_univZero >> simp []
QED

(* Lean: ConLeche.SetTheory.Tower.strict_sumSet  SetModel_TaggedSum.lean:134 *)
Theorem CL_SetTheory_Tower_strict_sumSet:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num). w <> 0 ==> (!(f:num -> 'V). CL_SetTheory_Strict L (CL_SetTheory_Tower_sumSet L w f)))
Proof
  rw [CL_SetTheory_Tower_sumSet_def, CL_SetTheory_sigmaSet_pos, CL_SetTheory_strict_sigmaPairs]
QED

(* Lean: ConLeche.SetTheory.Tower.IsTy_sumSet  SetModel_TaggedSum.lean:140 *)
Theorem CL_SetTheory_Tower_IsTy_sumSet:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(w:num) (f:num -> 'V). CL_SetTheory_IsTy L (CL_SetTheory_Tower_sumSet L w f))
Proof
  rw [CL_SetTheory_IsTy_def] >> Cases_on `w = 0` >>
  simp [CL_SetTheory_Tower_sumSet_zero_mem_univZero, CL_SetTheory_Tower_strict_sumSet]
QED
