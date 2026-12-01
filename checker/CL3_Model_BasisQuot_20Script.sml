Theory CL3_Model_BasisQuot_20
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_Semantics_WellDenoted
  CLT_SetTheory_Core CLT_SetTheory_Derive_Pt CLT_SetModel_Value CLT_SetTheory_Derive_Quot CLT_SetModel_Ops
  CL_SetTheory_Derive_Univ_1 CL_Semantics_Interp_1 CL_SetModel_Ops_3 CL3_SetTheory_Derive_Quot_1
  CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_Model_BasisQuot_1
  CL3_Model_BasisQuot_2 CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6
  CL3_Model_BasisQuot_7 CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9 CL3_Model_BasisQuot_10
  CL3_Model_BasisQuot_11 CL3_Model_BasisQuot_12 CL3_Model_BasisQuot_13 CL3_Model_BasisQuot_14
  CL3_Model_BasisQuot_15 CL3_Model_BasisQuot_16 CL3_Model_BasisQuot_17 CL3_Model_BasisQuot_18
  CL3_Model_BasisQuot_19
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.quotLiftRa_wellDenoted  Model_BasisQuot.lean:2227 *)
Theorem CL_Model_quotLiftRa_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(E:CL_Term_Term) (u:num) (v:num).
       (!(rho':num -> 'V) (TT:'V) (x:'V) (y:'V).
          L.Mem TT (CL_SetTheory_univ L v) ==>
          L.Mem x TT ==>
          L.Mem y TT ==>
          CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho' E) TT) x) y =
            CL_SetTheory_eqv L x y) ==>
       (!(rho':num -> 'V) (Aa:CL_Term_Term) (la:CL_Term_Term) (ra:CL_Term_Term).
          CL_Semantics_WellDenoted L rho' Aa ==>
          CL_Semantics_WellDenoted L rho' la ==>
          CL_Semantics_WellDenoted L rho' ra ==>
          L.Mem (CL_Semantics_interp L rho' Aa) (CL_SetTheory_univ L v) ==>
          L.Mem (CL_Semantics_interp L rho' la) (CL_Semantics_interp L rho' Aa) ==>
          L.Mem (CL_Semantics_interp L rho' ra) (CL_Semantics_interp L rho' Aa) ==>
          CL_Semantics_WellDenoted L rho'
            (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app E Aa) la) ra) /\
          L.Mem
            (CL_Semantics_interp L rho' (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app E Aa) la) ra))
            (CL_SetTheory_univZero L)) ==>
       (!(rho:num -> 'V). CL_Semantics_WellDenoted L rho (CL_Model_quotLiftRa E u v)))
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`E`, `u`, `v`]
    (MATCH_MP (Q.SPEC `L` CL_Model_quotLiftRa_facts) (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `rho` (ACCEPT_TAC o CONJUNCT1))
QED

(* Lean: ConLeche.Model.quotLiftV_fired  Model_BasisQuot.lean:2245 *)
Theorem CL_Model_quotLiftV_fired:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (v:num) (Aset:'V) (R:'V) (B:'V) (f:'V) (h:'V) (a:'V).
       L.Mem Aset (CL_SetTheory_univ L u) ==>
       L.Mem R (CL_SetModel_relSpace L Aset) ==>
       L.Mem B (CL_SetTheory_univ L v) ==>
       L.Mem f (CL_SetModel_piV L Aset (\(x:'V). B)) ==>
       L.Mem h (CL_SetModel_quotInvSpace L Aset R f) ==>
       L.Mem a Aset ==>
       CL_SetTheory_app L
         (CL_SetTheory_app L
            (CL_SetTheory_app L
               (CL_SetTheory_app L
                  (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetModel_quotLiftV L u v) Aset) R)
                  B)
               f)
            h)
         (CL_SetTheory_quotClass L u Aset R a) =
         CL_SetTheory_app L f a)
Proof
  rpt strip_tac >>
  `L.Mem (CL_SetTheory_quotClass L u Aset R a) (CL_SetTheory_quotSet L u Aset R)`
    by metis_tac [CL_SetTheory_quotClass_mem] >>
  asm_simp_tac std_ss [CL_SetModel_quotLiftV_app, CL_SetModel_quotLiftR_app] >>
  qspecl_then [`u`, `Aset`, `R`, `CL_SetTheory_quotClass L u Aset R a`] mp_tac
    (MATCH_MP (Q.SPEC `L` CL_SetTheory_qrep_spec) (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  asm_simp_tac std_ss [] >> strip_tac >>
  qspecl_then [`u`, `Aset`, `R`, `f`,
      `CL_SetTheory_qrep L u Aset R (CL_SetTheory_quotClass L u Aset R a)`, `a`] mp_tac
    (MATCH_MP (Q.SPEC `L` CL_SetTheory_app_eq_of_quotClass_eq)
      (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  asm_simp_tac std_ss [] >>
  metis_tac [CL_SetModel_quotInv_of_mem]
QED

(* Lean: ConLeche.Model.quotLiftRa_app  Model_BasisQuot.lean:2261 *)
Theorem CL_Model_quotLiftRa_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(E:CL_Term_Term) (u:num) (v:num).
       (!(rho':num -> 'V) (TT:'V) (x:'V) (y:'V).
          L.Mem TT (CL_SetTheory_univ L v) ==>
          L.Mem x TT ==>
          L.Mem y TT ==>
          CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho' E) TT) x) y =
            CL_SetTheory_eqv L x y) ==>
       (!(rho':num -> 'V) (Aa:CL_Term_Term) (la:CL_Term_Term) (ra:CL_Term_Term).
          CL_Semantics_WellDenoted L rho' Aa ==>
          CL_Semantics_WellDenoted L rho' la ==>
          CL_Semantics_WellDenoted L rho' ra ==>
          L.Mem (CL_Semantics_interp L rho' Aa) (CL_SetTheory_univ L v) ==>
          L.Mem (CL_Semantics_interp L rho' la) (CL_Semantics_interp L rho' Aa) ==>
          L.Mem (CL_Semantics_interp L rho' ra) (CL_Semantics_interp L rho' Aa) ==>
          CL_Semantics_WellDenoted L rho'
            (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app E Aa) la) ra) /\
          L.Mem
            (CL_Semantics_interp L rho' (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app E Aa) la) ra))
            (CL_SetTheory_univZero L)) ==>
       (!(rho:num -> 'V) (Aset:'V) (R:'V) (B:'V) (f:'V) (h:'V) (a:'V).
          L.Mem Aset (CL_SetTheory_univ L u) ==>
          L.Mem R (CL_SetModel_relSpace L Aset) ==>
          L.Mem B (CL_SetTheory_univ L v) ==>
          L.Mem f (CL_SetModel_piV L Aset (\(x:'V). B)) ==>
          L.Mem h (CL_SetModel_quotInvSpace L Aset R f) ==>
          L.Mem a Aset ==>
          CL_SetTheory_app L
            (CL_SetTheory_app L
               (CL_SetTheory_app L
                  (CL_SetTheory_app L
                     (CL_SetTheory_app L
                        (CL_SetTheory_app L (CL_Semantics_interp L rho (CL_Model_quotLiftRa E u v)) Aset)
                        R)
                     B)
                  f)
               h)
            a =
            CL_SetTheory_app L f a))
Proof
  rpt strip_tac >>
  `CL_SetTheory_IsTy L Aset` by metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
  `CL_Semantics_interp L
     (CL_Semantics_cons f (CL_Semantics_cons B (CL_Semantics_cons R (CL_Semantics_cons Aset rho))))
     (CL_Model_quotLiftInvTy E) = CL_SetModel_quotInvSpace L Aset R f`
    by (qspecl_then [`E`, `v`, `Aset`, `R`, `B`, `f`, `rho`] mp_tac
          (MATCH_MP (Q.SPEC `L` CL_Model_quotLiftInvTy_data)
            (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
        asm_simp_tac std_ss []) >>
  `!(x:'V) (r:num -> 'V). (CL_Semantics_cons x r 1 = r 0) /\
   (CL_Semantics_cons x r 2 = r 1) /\
   (CL_Semantics_cons x r 3 = r 2) /\
   (CL_Semantics_cons x r 4 = r 3)`
    by (rpt strip_tac >>
        CONV_TAC (LAND_CONV (RAND_CONV numLib.num_CONV)) >>
        PURE_REWRITE_TAC [CL_Semantics_cons_def] >> REFL_TAC) >>
  asm_simp_tac (srw_ss())
    [CL_Model_quotLiftRa_def, CL_Semantics_interp_def, CL_Model_quotRelTy_interp,
     CL_SetModel_app_lamV, CL_Semantics_cons_def]
QED
