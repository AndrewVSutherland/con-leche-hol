Theory CL3_Model_BasisQuot_19
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_Value CLT_SetTheory_Derive_Univ CLT_SetTheory_Core CLT_SetModel_Ops CLT_Term_Syntax
  CL_SetModel_Ops_3 CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Univ_1
  CL_Semantics_Interp_1 CLT_Semantics_WellDenoted CLT_SetTheory_Derive_Pt CL_SetModel_Ops_2
  CLT_SetTheory_Derive_TypeU CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2 CL3_Model_BasisQuot_3
  CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6 CL3_Model_BasisQuot_7 CL3_Model_BasisQuot_8
  CL3_Model_BasisQuot_9 CL3_Model_BasisQuot_10 CL3_Model_BasisQuot_11 CL3_Model_BasisQuot_12
  CL3_Model_BasisQuot_13 CL3_Model_BasisQuot_14 CL3_Model_BasisQuot_15 CL3_Model_BasisQuot_16
  CL3_Model_BasisQuot_17 CL3_Model_BasisQuot_18
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.quotLiftRaSpace  Model_BasisQuot.lean:2071 *)
Definition CL_Model_quotLiftRaSpace_def:
  (CL_Model_quotLiftRaSpace : 'V CL_SetTheory_ops -> num -> num -> 'V) (L:'V CL_SetTheory_ops) (u:num)
    (v:num) =
    CL_SetModel_piV L (CL_SetTheory_univ L u)
      (\(Aset:'V).
         CL_SetModel_piV L (CL_SetModel_relSpace L Aset)
           (\(R:'V).
              CL_SetModel_piV L (CL_SetTheory_univ L v)
                (\(B:'V).
                   CL_SetModel_piV L (CL_SetModel_piV L Aset (\(x:'V). B))
                     (\(f:'V).
                        CL_SetModel_piV L (CL_SetModel_quotInvSpace L Aset R f)
                          (\(x:'V). CL_SetModel_piV L Aset (\(x1:'V). B))))))
End

Theorem quotLift_lam_step[local]:
  !L rho dom body D FF.
    CL_SetTheory L /\
    CL_Semantics_interp L rho dom = D /\
    CL_Semantics_WellDenoted L rho dom /\
    CL_SetTheory_IsTy L D /\
    (!x. L.Mem x D ==>
      CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) body /\
      L.Mem (CL_Semantics_interp L (CL_Semantics_cons x rho) body) (FF x)) /\
    (!x. L.Mem x D ==> CL_SetTheory_IsTy L (FF x)) ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_lam dom body) /\
    L.Mem (CL_Semantics_interp L rho (CL_Term_Term_lam dom body))
      (CL_SetModel_piV L D FF)
Proof
  rpt gen_tac >> strip_tac >> gvs [] >>
  irule CL_Model_WellDenoted_lam_piV >> simp []
QED

Theorem quotLift_cons_indices[local]:
  !x rho.
    CL_Semantics_cons x rho 1 = rho 0 /\
    CL_Semantics_cons x rho 2 = rho 1 /\
    CL_Semantics_cons x rho 3 = rho 2 /\
    CL_Semantics_cons x rho 4 = rho 3
Proof
  REWRITE_TAC (CL_Semantics_cons_def ::
    map (GSYM o EVAL) [``SUC 0``, ``SUC 1``, ``SUC 2``, ``SUC 3``])
QED

(* Lean: ConLeche.Model.quotLiftRa_facts  Model_BasisQuot.lean:2081 *)
Theorem CL_Model_quotLiftRa_facts:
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
       (!(rho:num -> 'V).
          CL_Semantics_WellDenoted L rho (CL_Model_quotLiftRa E u v) /\
          L.Mem (CL_Semantics_interp L rho (CL_Model_quotLiftRa E u v)) (CL_Model_quotLiftRaSpace L u v)))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >> disch_tac >> gen_tac >>
  rewrite_tac [CL_Model_quotLiftRa_def, CL_Model_quotLiftRaSpace_def] >>
  let
    val bvars = [CL_Semantics_interp_bvar, CL_Semantics_cons_def,
                 quotLift_cons_indices]
    val wd = CONJUNCTS CL_Semantics_WellDenoted_def
    val wd_atom = [List.nth (wd, 7), List.nth (wd, 8)]
    val lam_step = irule quotLift_lam_step >>
      asm_simp_tac (srw_ss ()) [CL_SetModel_IsTy_piV]
    val sort_step = lam_step >>
      asm_simp_tac (srw_ss ()) (CL_Semantics_interp_sort :: CL_SetTheory_IsTy_univ :: wd_atom)
  in
    sort_step >> qx_gen_tac `Aset` >> strip_tac >>
    `CL_SetTheory_IsTy L Aset` by metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
    lam_step >> asm_simp_tac (srw_ss ()) [CL_Model_quotRelTy_interp, CL_Model_IsTy_relSpace] >>
    asm_simp_tac (srw_ss ()) (CL_Model_quotRelTy_wellDenoted :: bvars) >>
    qx_gen_tac `R` >> strip_tac >>
    sort_step >> qx_gen_tac `B` >> strip_tac >>
    `CL_SetTheory_IsTy L B` by metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
    lam_step >> asm_simp_tac (srw_ss ()) (CL_Semantics_interp_pi :: hd wd :: wd_atom @ bvars) >>
    qx_gen_tac `f` >> strip_tac >>
    (drule_then (qspecl_then [`E`, `v`, `Aset`, `R`, `B`, `f`, `rho`] mp_tac)
      CL_Model_quotLiftInvTy_data) >>
    impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
    lam_step >> asm_simp_tac (srw_ss ()) [CL_SetModel_quotInvSpace_def, CL_SetModel_IsTy_piV] >>
    qx_gen_tac `h` >> strip_tac >>
    lam_step >>
    asm_simp_tac (srw_ss ()) (wd_atom @ bvars) >>
    qx_gen_tac `a` >> strip_tac >>
    drule_then (qspecl_then
      [`CL_Semantics_cons a (CL_Semantics_cons h (CL_Semantics_cons f
           (CL_Semantics_cons B (CL_Semantics_cons R (CL_Semantics_cons Aset rho)))))`,
       `CL_Term_Term_bvar 2`, `CL_Term_Term_bvar 0`, `Aset`, `\x. B`] mp_tac)
      CL_Model_WellDenoted_app_fibre >>
    asm_simp_tac (srw_ss ()) (wd_atom @ bvars)
  end
QED
