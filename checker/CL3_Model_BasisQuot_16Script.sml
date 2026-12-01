Theory CL3_Model_BasisQuot_16
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CL_SetModel_Ops_2 CL_SetTheory_Derive_Univ_1 CL_Semantics_Interp_1 CLT_SetModel_Value CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CLT_Semantics_WellDenoted CL_SetModel_Ops_3 CLT_SetTheory_Core CLT_SetModel_Ops
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_TypeU CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2
  CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6 CL3_Model_BasisQuot_7
  CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9 CL3_Model_BasisQuot_10 CL3_Model_BasisQuot_11
  CL3_Model_BasisQuot_12 CL3_Model_BasisQuot_13 CL3_Model_BasisQuot_14 CL3_Model_BasisQuot_15
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.quotLiftInvTy  Model_BasisQuot.lean:1721 *)
Definition CL_Model_quotLiftInvTy_def:
  (CL_Model_quotLiftInvTy : CL_Term_Term -> CL_Term_Term) (E:CL_Term_Term) =
    CL_Term_Term_pi (CL_Term_Term_bvar 3)
      (CL_Term_Term_pi (CL_Term_Term_bvar 4)
         (CL_Term_Term_pi
            (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_bvar 4) (CL_Term_Term_bvar 1))
               (CL_Term_Term_bvar 0))
            (CL_Term_Term_app
               (CL_Term_Term_app (CL_Term_Term_app E (CL_Term_Term_bvar 4))
                  (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 2)))
               (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 1)))))
End

(* Lean: ConLeche.Model.quotLiftTy  Model_BasisQuot.lean:1729 *)
Definition CL_Model_quotLiftTy_def:
  (CL_Model_quotLiftTy : CL_Term_Term -> num -> num -> CL_Term_Term) (E:CL_Term_Term) (u:num) (v:num) =
    CL_Term_Term_pi (CL_Term_Term_sort u)
      (CL_Term_Term_pi CL_Model_quotRelTy
         (CL_Term_Term_pi (CL_Term_Term_sort v)
            (CL_Term_Term_pi (CL_Term_Term_pi (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 1))
               (CL_Term_Term_pi (CL_Model_quotLiftInvTy E)
                  (CL_Term_Term_pi (CL_Model_quotApp u 4 3) (CL_Term_Term_bvar 3))))))
End

val inv_cons_simps = CL_Semantics_cons_def ::
  List.tabulate (4, fn i =>
    CONV_RULE (LHS_CONV (RAND_CONV computeLib.EVAL_CONV))
      (Q.INST [`i` |-> [ANTIQUOTE (numSyntax.term_of_int i)]]
        (List.last (BODY_CONJUNCTS CL_Semantics_cons_def))));

val inv_interp_simps = CL_Semantics_interp_def :: inv_cons_simps;
val inv_wd_simps = List.map (List.nth o (fn i =>
  (BODY_CONJUNCTS CL_Semantics_WellDenoted_def, i))) [0,7];

(* Lean: ConLeche.Model.quotLiftInvTy_data  Model_BasisQuot.lean:1738 *)
Theorem CL_Model_quotLiftInvTy_data:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(E:CL_Term_Term) (v:num) (Aset:'V) (R:'V) (B:'V) (f:'V) (rho:num -> 'V).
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
       L.Mem R (CL_SetModel_relSpace L Aset) ==>
       CL_SetTheory_IsTy L Aset ==>
       L.Mem B (CL_SetTheory_univ L v) ==>
       L.Mem f (CL_SetModel_piV L Aset (\(x:'V). B)) ==>
       CL_Semantics_interp L
         (CL_Semantics_cons f (CL_Semantics_cons B (CL_Semantics_cons R (CL_Semantics_cons Aset rho))))
         (CL_Model_quotLiftInvTy E) =
         CL_SetModel_quotInvSpace L Aset R f /\
       CL_Semantics_WellDenoted L
         (CL_Semantics_cons f (CL_Semantics_cons B (CL_Semantics_cons R (CL_Semantics_cons Aset rho))))
         (CL_Model_quotLiftInvTy E))
Proof
  rpt (gen_tac ORELSE disch_tac)
  >> `!a. L.Mem a Aset ==> L.Mem (CL_SetTheory_app L f a) B` by
      (rpt strip_tac >>
       mp_tac (Q.SPECL [`L`, `Aset`, `f`, `a`, `\x. B`] CL_SetModel_app_mem_piV) >> simp [])
  >> `!a. L.Mem a Aset ==> CL_SetModel_AppliesTo L f a` by
      (rpt strip_tac >>
       mp_tac (Q.SPECL [`L`, `Aset`, `f`, `a`, `\x. B`] CL_SetModel_appliesTo_of_mem_piV) >> simp [])
  >> `!a b w. L.Mem a Aset /\ L.Mem b Aset ==>
        let r = CL_Semantics_cons w (CL_Semantics_cons b (CL_Semantics_cons a
                    (CL_Semantics_cons f (CL_Semantics_cons B (CL_Semantics_cons R
                    (CL_Semantics_cons Aset rho)))))) in
        let t = CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_app E (CL_Term_Term_bvar 4))
                    (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 2)))
                    (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 1)) in
        CL_Semantics_WellDenoted L r t /\ CL_SetTheory_IsTy L (CL_Semantics_interp L r t)` by
      (rpt gen_tac >> strip_tac >> simp [] >>
       qpat_x_assum `!r (Aa:CL_Term_Term) (la:CL_Term_Term) (ra:CL_Term_Term). _ ==> _` (qspecl_then
        [`CL_Semantics_cons w (CL_Semantics_cons b (CL_Semantics_cons a
           (CL_Semantics_cons f (CL_Semantics_cons B (CL_Semantics_cons R
           (CL_Semantics_cons Aset rho))))))`, `CL_Term_Term_bvar 4`,
         `CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 2)`,
         `CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 1)`] mp_tac) >>
       simp (CL_Semantics_WellDenoted_def :: inv_interp_simps) >>
       strip_tac >> simp [] >>
       irule (Q.INST [`n` |-> `0`] CL_SetTheory_IsTy_of_mem_univ) >>
       simp [CL_SetTheory_univ_zero])
  >> simp ([CL_Model_quotLiftInvTy_def, CL_SetModel_quotInvSpace_def,
            CL_SetModel_IsTy_piV] @ inv_wd_simps @ inv_interp_simps)
  >> conj_tac
  >- (rpt (irule CL_SetModel_piV_congr >> simp [] >> rpt strip_tac) >>
      first_x_assum irule >> simp [])
  >> qx_gen_tac `a` >> disch_tac >> qx_gen_tac `b` >> disch_tac
  >> fs [CL_SetModel_relSpace_def]
  >> `L.Mem (CL_SetTheory_app L R a)
            (CL_SetModel_piV L Aset (\x. CL_SetTheory_univ L 0))` by
      (mp_tac (Q.SPECL [`L`, `Aset`, `R`, `a`,
        `\x. CL_SetModel_piV L Aset (\y. CL_SetTheory_univ L 0)`]
        CL_SetModel_app_mem_piV) >> simp [])
  >> rpt conj_tac
  >- (simp (CL_Semantics_WellDenoted_def :: inv_interp_simps) >> conj_tac
      >- (mp_tac (Q.SPECL [`L`, `Aset`, `R`, `a`,
            `\x. CL_SetModel_piV L Aset (\y. CL_SetTheory_univ L 0)`]
            CL_SetModel_appliesTo_of_mem_piV) >> simp [])
      >> mp_tac (Q.SPECL [`L`, `Aset`, `CL_SetTheory_app L R a`, `b`,
           `\x. CL_SetTheory_univ L 0`] CL_SetModel_appliesTo_of_mem_piV) >> simp [])
  >- (irule (Q.INST [`n` |-> `0`] CL_SetTheory_IsTy_of_mem_univ) >>
      mp_tac (Q.SPECL [`L`, `Aset`, `CL_SetTheory_app L R a`, `b`,
        `\x. CL_SetTheory_univ L 0`] CL_SetModel_app_mem_piV) >> simp [])
  >> qx_gen_tac `w` >> disch_tac >>
  qpat_x_assum `!a b w. _ /\ _ ==> _` (qspecl_then [`a`, `b`, `w`] mp_tac) >>
  simp inv_interp_simps
QED
