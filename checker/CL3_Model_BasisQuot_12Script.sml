Theory CL3_Model_BasisQuot_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetModel_Value CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs
  CL_SetTheory_Derive_Univ_1 CL_Semantics_Interp_1 CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted CLT_SetTheory_Derive_Quot
  CLT_SetTheory_Core CLT_SetTheory_Derive_Pt CLT_Model_Currency CLT_SetTheory_Derive_TypeU
  CL3_SetTheory_Derive_Quot_1 CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2 CL3_Model_BasisQuot_3
  CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6 CL3_Model_BasisQuot_7 CL3_Model_BasisQuot_8
  CL3_Model_BasisQuot_9 CL3_Model_BasisQuot_10 CL3_Model_BasisQuot_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem quotSound_pi[local]:
  CL_SetTheory L /\ CL_Semantics_WellDenoted L rho A /\
  CL_SetTheory_IsTy L (CL_Semantics_interp L rho A) /\
  (!x. L.Mem x (CL_Semantics_interp L rho A) ==>
       CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) B /\
       L.Mem (CL_Semantics_interp L (CL_Semantics_cons x rho) B)
             (CL_SetTheory_univZero L)) ==>
  CL_Semantics_WellDenoted L rho (CL_Term_Term_pi A B) /\
  L.Mem (CL_Semantics_interp L rho (CL_Term_Term_pi A B))
        (CL_SetTheory_univZero L)
Proof
  strip_tac >> irule CL_Model_WellDenoted_pi_zero >> metis_tac []
QED

Theorem quotSound_cons_pos[local]:
  0 < n ==> CL_Semantics_cons x rho n = rho (PRE n)
Proof
  Cases_on `n` >> simp [CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.quotSoundTy_wellDenoted  Model_BasisQuot.lean:1432 *)
Theorem CL_Model_quotSoundTy_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(E:CL_Term_Term) (u:num) (rho:num -> 'V).
       (!(rho':num -> 'V) (Aa:CL_Term_Term) (la:CL_Term_Term) (ra:CL_Term_Term).
          CL_Semantics_WellDenoted L rho' Aa ==>
          CL_Semantics_WellDenoted L rho' la ==>
          CL_Semantics_WellDenoted L rho' ra ==>
          L.Mem (CL_Semantics_interp L rho' Aa) (CL_SetTheory_univ L u) ==>
          L.Mem (CL_Semantics_interp L rho' la) (CL_Semantics_interp L rho' Aa) ==>
          L.Mem (CL_Semantics_interp L rho' ra) (CL_Semantics_interp L rho' Aa) ==>
          CL_Semantics_WellDenoted L rho'
            (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app E Aa) la) ra) /\
          L.Mem
            (CL_Semantics_interp L rho' (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app E Aa) la) ra))
            (CL_SetTheory_univZero L)) ==>
       CL_Model_WellDenotedTy L rho (CL_Model_quotSoundTy E u))
Proof
  gen_tac >> strip_tac >> rpt gen_tac >> disch_tac >>
  qsuff_tac `CL_Semantics_WellDenoted L rho (CL_Model_quotSoundTy E u) /\
             L.Mem (CL_Semantics_interp L rho (CL_Model_quotSoundTy E u))
                   (CL_SetTheory_univZero L)`
  >- simp [CL_Model_WellDenotedTy_def, CL_SetTheory_IsTy_def] >>
  rewrite_tac [CL_Model_quotSoundTy_def] >>
  irule quotSound_pi >>
  simp [CL_Semantics_WellDenoted_sort, CL_Semantics_interp_sort, CL_SetTheory_IsTy_univ] >>
  qx_gen_tac `Aset` >> strip_tac >>
  `CL_SetTheory_IsTy L Aset` by metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
  irule quotSound_pi >>
  simp [CL_Model_quotRelTy_interp, CL_Model_IsTy_relSpace,
        CL_Model_quotRelTy_wellDenoted, CL_Semantics_cons_def] >>
  qx_gen_tac `R` >> strip_tac >>
  irule quotSound_pi >>
  simp [CL_Semantics_WellDenoted_bvar, CL_Semantics_interp_bvar,
        CL_Semantics_cons_def, quotSound_cons_pos] >>
  qx_gen_tac `a` >> strip_tac >>
  irule quotSound_pi >>
  simp [CL_Semantics_WellDenoted_bvar, CL_Semantics_interp_bvar,
        CL_Semantics_cons_def, quotSound_cons_pos] >>
  qx_gen_tac `b` >> strip_tac >>
  qabbrev_tac `rr = CL_Semantics_cons b (CL_Semantics_cons a
                    (CL_Semantics_cons R (CL_Semantics_cons Aset rho)))` >>
  qpat_assum `CL_SetTheory L` (fn th =>
    qspecl_then [`2`,`1`,`0`,`rr`,`Aset`,`R`,`a`,`b`] (mp_tac o PURE_REWRITE_RULE [AND_IMP_INTRO])
      (MATCH_MP CL_Model_relApp_data th)) >>
  impl_tac
  >- simp [Abbr`rr`, CL_Semantics_cons_def, quotSound_cons_pos] >>
  strip_tac >>
  `CL_SetTheory_IsTy L (CL_SetTheory_app L (CL_SetTheory_app L R a) b)`
    by metis_tac [CL_Model_IsTy_relV_app] >>
  irule quotSound_pi >> simp [] >>
  qx_gen_tac `w` >> strip_tac >>
  qabbrev_tac `rrw = CL_Semantics_cons w rr` >>
  qpat_assum `CL_SetTheory L` (fn th =>
    qspecl_then [`u`,`4`,`3`,`rrw`,`Aset`,`R`] (mp_tac o PURE_REWRITE_RULE [AND_IMP_INTRO])
      (MATCH_MP CL_Model_quotApp_data th)) >>
  impl_tac
  >- simp [Abbr`rrw`, Abbr`rr`, CL_Semantics_cons_def, quotSound_cons_pos] >>
  strip_tac >>
  qpat_assum `CL_SetTheory L` (fn th =>
    qspecl_then [`u`,`4`,`3`,`2`,`rrw`,`Aset`,`R`,`a`] (mp_tac o PURE_REWRITE_RULE [AND_IMP_INTRO])
      (MATCH_MP CL_Model_quotMkApp_data th)) >>
  impl_tac
  >- simp [Abbr`rrw`, Abbr`rr`, CL_Semantics_cons_def, quotSound_cons_pos] >>
  strip_tac >>
  qpat_assum `CL_SetTheory L` (fn th =>
    qspecl_then [`u`,`4`,`3`,`1`,`rrw`,`Aset`,`R`,`b`] (mp_tac o PURE_REWRITE_RULE [AND_IMP_INTRO])
      (MATCH_MP CL_Model_quotMkApp_data th)) >>
  impl_tac
  >- simp [Abbr`rrw`, Abbr`rr`, CL_Semantics_cons_def, quotSound_cons_pos] >>
  strip_tac >>
  first_x_assum (qspecl_then
    [`rrw`, `CL_Model_quotApp u 4 3`, `CL_Model_quotMkApp u 4 3 2`,
     `CL_Model_quotMkApp u 4 3 1`] mp_tac) >>
  simp [CL_SetTheory_quotSet_mem_univ, CL_SetTheory_quotClass_mem]
QED
