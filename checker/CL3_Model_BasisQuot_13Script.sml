Theory CL3_Model_BasisQuot_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pt CL_SetModel_Ops_1 CLT_SetTheory_Core CLT_SetModel_Ops CL_Semantics_Interp_1
  CLT_Term_Syntax CLT_SetModel_Value CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs
  CL_SetTheory_Derive_Univ_1 CLT_Semantics_WellDenoted CLT_SetTheory_Derive_Quot CL3_SetModel_Ops_1
  CL3_SetModel_Ops_2 CL3_SetTheory_Derive_Quot_1 CL3_SetTheory_Derive_Pt_1 CL3_Model_BasisQuot_1
  CL3_Model_BasisQuot_2 CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6
  CL3_Model_BasisQuot_7 CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9 CL3_Model_BasisQuot_10
  CL3_Model_BasisQuot_11 CL3_Model_BasisQuot_12
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.pt_tv  Model_BasisQuot.lean:1561 *)
Theorem CL_Model_pt_tv:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (B:'V -> 'V).
       (!(x:'V). L.Mem x A ==> L.Mem (B x) (CL_SetTheory_univZero L) /\ L.Mem (CL_SetTheory_pt L) (B x)) ==>
       L.Mem (CL_SetModel_piV L A B) (CL_SetTheory_univZero L) /\
       L.Mem (CL_SetTheory_pt L) (CL_SetModel_piV L A B))
Proof
  rpt strip_tac >>
  `CL_SetModel_piV L A B = CL_SetModel_piR L 0 A B` by
    (irule CL_SetModel_piV_eq_zero >> simp []) >>
  simp [CL_SetModel_piR_zero_mem_univZero] >>
  irule CL_SetModel_pt_mem_piR_zero >> simp [] >>
  gen_tac >> disch_tac >> qexists_tac `CL_SetTheory_pt L` >> simp []
QED

Theorem quotSound_cons_small[local]:
  CL_Semantics_cons x rho 1 = rho 0 /\
  CL_Semantics_cons x rho 2 = rho 1 /\
  CL_Semantics_cons x rho 3 = rho 2 /\
  CL_Semantics_cons x rho 4 = rho 3
Proof
  REWRITE_TAC [DECIDE ``1 = SUC 0``, DECIDE ``2 = SUC (SUC 0)``,
               DECIDE ``3 = SUC (SUC (SUC 0))``,
               DECIDE ``4 = SUC (SUC (SUC (SUC 0)))``, CL_Semantics_cons_def]
QED

Theorem quotSound_pt_pi[local]:
  CL_SetTheory L ==>
  (!x. L.Mem x A ==> L.Mem (B x) (CL_SetTheory_univZero L) /\
                      L.Mem (CL_SetTheory_pt L) (B x)) ==>
  L.Mem (CL_SetTheory_pt L) (CL_SetModel_piV L A B)
Proof
  strip_tac >> disch_tac >>
  drule CL_Model_pt_tv >> disch_then (qspecl_then [`A`, `B`] mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.quotSoundTy_mem  Model_BasisQuot.lean:1569 *)
Theorem CL_Model_quotSoundTy_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(E:CL_Term_Term) (u:num) (rho:num -> 'V).
       (!(rho':num -> 'V) (TT:'V) (a:'V) (b:'V).
          L.Mem TT (CL_SetTheory_univ L u) ==>
          L.Mem a TT ==>
          L.Mem b TT ==>
          CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho' E) TT) a) b =
            CL_SetTheory_eqv L a b) ==>
       L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L rho (CL_Model_quotSoundTy E u)))
Proof
  rpt strip_tac >>
  simp [CL_Model_quotSoundTy_def, CL_Semantics_interp_pi, CL_Semantics_interp_sort,
        CL_Model_quotRelTy_interp, CL_Semantics_interp_bvar,
        CL_Semantics_cons_def, quotSound_cons_small] >>
  irule quotSound_pt_pi >> simp [] >>
  gen_tac >> disch_tac >> rename1 `L.Mem Aset (CL_SetTheory_univ L u)` >>
  irule CL_Model_pt_tv >> simp [] >>
  gen_tac >> disch_tac >> rename1 `L.Mem R (CL_SetModel_relSpace L Aset)` >>
  irule CL_Model_pt_tv >> simp [] >>
  qx_gen_tac `a` >> disch_tac >>
  irule CL_Model_pt_tv >> simp [] >>
  qx_gen_tac `b` >> disch_tac >>
  irule CL_Model_pt_tv >> simp [CL_Semantics_interp_app, CL_Semantics_interp_bvar,
                               CL_Semantics_cons_def, quotSound_cons_small] >>
  qx_gen_tac `w` >> disch_tac >>
  qabbrev_tac `rho5 = CL_Semantics_cons w
    (CL_Semantics_cons b (CL_Semantics_cons a
      (CL_Semantics_cons R (CL_Semantics_cons Aset rho))))` >>
  `rho5 4 = Aset /\ rho5 3 = R /\ rho5 2 = a /\ rho5 1 = b` by
    simp [Abbr `rho5`, CL_Semantics_cons_def, quotSound_cons_small] >>
  `CL_Semantics_interp L rho5 (CL_Model_quotApp u 4 3) =
    CL_SetTheory_quotSet L u Aset R` by
    (drule CL_Model_quotApp_data >>
     disch_then (qspecl_then [`u`, `4`, `3`, `rho5`, `Aset`, `R`] mp_tac) >> simp []) >>
  `CL_Semantics_interp L rho5 (CL_Model_quotMkApp u 4 3 2) =
    CL_SetTheory_quotClass L u Aset R a` by
    (drule CL_Model_quotMkApp_data >>
     disch_then (qspecl_then [`u`, `4`, `3`, `2`, `rho5`, `Aset`, `R`, `a`] mp_tac) >> simp []) >>
  `CL_Semantics_interp L rho5 (CL_Model_quotMkApp u 4 3 1) =
    CL_SetTheory_quotClass L u Aset R b` by
    (drule CL_Model_quotMkApp_data >>
     disch_then (qspecl_then [`u`, `4`, `3`, `1`, `rho5`, `Aset`, `R`, `b`] mp_tac) >> simp []) >>
  `CL_SetTheory_quotClass L u Aset R a = CL_SetTheory_quotClass L u Aset R b` by
    (drule CL_SetTheory_quotSound >>
     disch_then (qspecl_then [`u`, `Aset`, `R`, `a`, `b`, `w`] mp_tac) >> simp []) >>
  simp [CL_Semantics_interp_app, CL_SetTheory_quotSet_mem_univ,
        CL_SetTheory_quotClass_mem, CL_SetTheory_eqv_mem_univZero,
        CL_SetTheory_pt_mem_eqv_self]
QED
