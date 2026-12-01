Theory CL3_Model_BasisQuot_17
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetModel_Value CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs
  CL_SetTheory_Derive_Univ_1 CL_Semantics_Interp_1 CLT_Semantics_WellDenoted CLT_SetTheory_Derive_Quot
  CLT_SetTheory_Core CLT_SetModel_Ops CLT_SetTheory_Derive_Pt CL_SetModel_Ops_2 CL_SetModel_Ops_3 CLT_Model_Currency
  CLT_SetTheory_Derive_TypeU CL3_SetTheory_Derive_Quot_1 CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2
  CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6 CL3_Model_BasisQuot_7
  CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9 CL3_Model_BasisQuot_10 CL3_Model_BasisQuot_11
  CL3_Model_BasisQuot_12 CL3_Model_BasisQuot_13 CL3_Model_BasisQuot_14 CL3_Model_BasisQuot_15
  CL3_Model_BasisQuot_16
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem quotLiftTy_cons_index[local]:
  (!x rho. CL_Semantics_cons x rho 1 = rho 0) /\
  (!x rho. CL_Semantics_cons x rho 2 = rho 1) /\
  (!x rho. CL_Semantics_cons x rho 3 = rho 2) /\
  (!x rho. CL_Semantics_cons x rho 4 = rho 3)
Proof
  PURE_REWRITE_TAC (map (GSYM o EVAL)
    [``SUC 0``, ``SUC (SUC 0)``, ``SUC (SUC (SUC 0))``,
     ``SUC (SUC (SUC (SUC 0)))``]) >>
  REWRITE_TAC [CL_Semantics_cons_def]
QED

Theorem quotLiftTy_pi_body[local]:
  CL_SetTheory L ==>
  CL_Semantics_WellDenoted L rho Aa /\
  CL_SetTheory_IsTy L (CL_Semantics_interp L rho Aa) /\
  (!x. L.Mem x (CL_Semantics_interp L rho Aa) ==>
       CL_Semantics_WellDenoted L (CL_Semantics_cons x rho)
         (CL_Term_Term_pi B Cc)) ==>
  CL_Semantics_WellDenoted L rho (CL_Term_Term_pi Aa (CL_Term_Term_pi B Cc))
Proof
  rpt strip_tac >>
  irule CL_Model_WellDenoted_pi_of >> simp [CL_Model_IsTy_interp_pi]
QED

(* Lean: ConLeche.Model.quotLiftTy_wellDenoted  Model_BasisQuot.lean:1864 *)
Theorem CL_Model_quotLiftTy_wellDenoted:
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
       (!(rho:num -> 'V). CL_Model_WellDenotedTy L rho (CL_Model_quotLiftTy E u v)))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_SetTheory L` (fn setth =>
    let
      val pi_body = MATCH_MP quotLiftTy_pi_body setth
      val idx = [CL_Semantics_cons_def, quotLiftTy_cons_index]
      val interp_idx = CL_Semantics_interp_def :: idx
      val interp_rel = MATCH_MP CL_Model_quotRelTy_interp setth
    in
      assume_tac setth >>
      simp [CL_Model_quotLiftTy_def, CL_Model_WellDenotedTy_def,
            CL_Model_IsTy_interp_pi] >>
      MATCH_MP_TAC pi_body >>
      conj_tac >- simp [CL_Semantics_WellDenoted_def] >>
      simp [CL_Semantics_interp_def, CL_SetTheory_IsTy_univ] >>
      Q.X_GEN_TAC `Aset` >> disch_tac >>
      `CL_SetTheory_IsTy L Aset` by metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
      MATCH_MP_TAC pi_body >>
      conj_tac >- simp [MATCH_MP CL_Model_quotRelTy_wellDenoted setth,
                        CL_Semantics_cons_def] >>
      simp [interp_rel, CL_Model_IsTy_relSpace] >>
      Q.X_GEN_TAC `R` >> disch_tac >>
      MATCH_MP_TAC pi_body >>
      conj_tac >- simp [CL_Semantics_WellDenoted_def] >>
      simp [CL_Semantics_interp_def, CL_SetTheory_IsTy_univ] >>
      Q.X_GEN_TAC `B` >> disch_tac >>
      MATCH_MP_TAC pi_body >>
      conj_tac >- (simp (CL_Semantics_WellDenoted_def :: interp_idx) >>
                   metis_tac [CL_SetTheory_IsTy_of_mem_univ]) >>
      conj_tac >- simp [CL_Model_IsTy_interp_pi] >>
      simp interp_idx >>
      Q.X_GEN_TAC `f` >> disch_tac >>
      mp_tac (Q.SPECL [`E`,`v`,`Aset`,`R`,`B`,`f`,`rho`]
        (MATCH_MP CL_Model_quotLiftInvTy_data setth)) >>
      rpt (impl_tac >- asm_rewrite_tac []) >> strip_tac >>
      MATCH_MP_TAC pi_body >>
      simp [CL_SetModel_quotInvSpace_def, CL_SetModel_IsTy_piV] >>
      Q.X_GEN_TAC `h` >> disch_tac >>
      mp_tac (Q.SPECL [`u`,`4`,`3`,
        `CL_Semantics_cons h (CL_Semantics_cons f (CL_Semantics_cons B
          (CL_Semantics_cons R (CL_Semantics_cons Aset rho))))`,`Aset`,`R`]
        (MATCH_MP CL_Model_quotApp_data setth)) >>
      simp idx >> strip_tac >>
      irule CL_Model_WellDenoted_pi_of >>
      simp (CL_Semantics_WellDenoted_def :: interp_idx) >>
      metis_tac [CL_SetTheory_IsTy_of_mem_univ, CL_SetTheory_quotSet_mem_univ]
    end)
QED
