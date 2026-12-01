Theory CL3_Model_BasisEq_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_Verify_EnvPreds CLT_SetTheory_Derive_Univ CLT_SetTheory_Core CLT_SetModel_Ops
  CLT_SetTheory_Derive_Pt CL_SetModel_Ops_2 CL_SetModel_Ops_3 CLT_Semantics_Interp CL_SetTheory_Derive_Univ_1
  CL_Semantics_Interp_1 CLT_Semantics_WellDenoted CLT_Model_Currency CLT_SetTheory_Derive_TypeU
  CLT_SetTheory_Derive_Graphs CL_Semantics_WellDenoted_1 CL_SetTheory_Basic_1 CL3_Verify_EnvPreds_1
  CL3_SetTheory_Derive_Pt_1 CL3_SetTheory_Derive_Univ_1 CL3_Semantics_EqTower_1 CL3_Model_BasisEq_1
  CL3_Model_BasisEq_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.eqRecMotiveTy  Model_BasisEq.lean:292 *)
Definition CL_Model_eqRecMotiveTy_def:
  (CL_Model_eqRecMotiveTy : (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) =
    CL_Term_Term_pi (CL_Term_Term_bvar 1)
      (CL_Term_Term_pi (CL_Model_eqSpine psi 2 1 0) (CL_Term_Term_sort (psi CL_u1N)))
End

(* Lean: ConLeche.Model.eqRecMinorTy  Model_BasisEq.lean:296 *)
Definition CL_Model_eqRecMinorTy_def:
  (CL_Model_eqRecMinorTy : (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) =
    CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_bvar 0) (CL_Term_Term_bvar 1))
      (CL_Model_eqReflSpine psi 2 1)
End

(* Lean: ConLeche.Model.eqRecTy  Model_BasisEq.lean:300 *)
Definition CL_Model_eqRecTy_def:
  (CL_Model_eqRecTy : (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) =
    CL_Term_Term_pi (CL_Term_Term_sort (psi CL_uN))
      (CL_Term_Term_pi (CL_Term_Term_bvar 0)
         (CL_Term_Term_pi (CL_Model_eqRecMotiveTy psi)
            (CL_Term_Term_pi (CL_Model_eqRecMinorTy psi)
               (CL_Term_Term_pi (CL_Term_Term_bvar 3)
                  (CL_Term_Term_pi (CL_Model_eqSpine psi 4 3 0)
                     (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_bvar 3) (CL_Term_Term_bvar 1))
                        (CL_Term_Term_bvar 0)))))))
End

(* Lean: ConLeche.Model.eqRecRa  Model_BasisEq.lean:310 *)
Definition CL_Model_eqRecRa_def:
  (CL_Model_eqRecRa : (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) =
    CL_Term_Term_lam (CL_Term_Term_sort (psi CL_uN))
      (CL_Term_Term_lam (CL_Term_Term_bvar 0)
         (CL_Term_Term_lam (CL_Model_eqRecMotiveTy psi)
            (CL_Term_Term_lam (CL_Model_eqRecMinorTy psi) (CL_Term_Term_bvar 0))))
End

(* Lean: ConLeche.Model.eqRecMotiveSpace  Model_BasisEq.lean:318 *)
Definition CL_Model_eqRecMotiveSpace_def:
  (CL_Model_eqRecMotiveSpace : 'V CL_SetTheory_ops -> num -> 'V -> 'V -> 'V) (L:'V CL_SetTheory_ops)
    (u1:num)
    (Aset:'V)
    (a:'V) =
    CL_SetModel_piV L Aset
      (\(b:'V). CL_SetModel_piV L (CL_SetTheory_eqv L a b) (\(x:'V). CL_SetTheory_univ L u1))
End

Theorem eqRec_cons_indices[local]:
  CL_Semantics_cons x rho 1 = rho 0 /\
  CL_Semantics_cons x rho 2 = rho 1
Proof
  PURE_REWRITE_TAC [GSYM (EVAL ``SUC 1``), GSYM (EVAL ``SUC 0``)] >>
  REWRITE_TAC [CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.eqRecMotiveTy_data  Model_BasisEq.lean:323 *)
Theorem CL_Model_eqRecMotiveTy_data:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (Aset:'V) (a:'V) (rho:num -> 'V).
       L.Mem Aset (CL_SetTheory_univ L (psi CL_uN)) ==>
       L.Mem a Aset ==>
       CL_Semantics_interp L (CL_Semantics_cons a (CL_Semantics_cons Aset rho)) (CL_Model_eqRecMotiveTy psi) =
         CL_Model_eqRecMotiveSpace L (psi CL_u1N) Aset a /\
       CL_Model_WellDenotedTy L (CL_Semantics_cons a (CL_Semantics_cons Aset rho))
         (CL_Model_eqRecMotiveTy psi))
Proof
  rpt strip_tac >>
  `!b. L.Mem b Aset ==>
      CL_Semantics_interp L (CL_Semantics_cons b (CL_Semantics_cons a (CL_Semantics_cons Aset rho)))
        (CL_Model_eqSpine psi 2 1 0) = CL_SetTheory_eqv L a b /\
      CL_Semantics_WellDenoted L (CL_Semantics_cons b (CL_Semantics_cons a (CL_Semantics_cons Aset rho)))
        (CL_Model_eqSpine psi 2 1 0)` by
    (rpt gen_tac >> disch_tac >>
     drule_then (qspecl_then [`psi`, `2`, `1`, `0`,
       `CL_Semantics_cons b (CL_Semantics_cons a (CL_Semantics_cons Aset rho))`,
       `Aset`, `a`, `b`] mp_tac) CL_Model_eqSpine_interp >>
     simp [eqRec_cons_indices, CL_Semantics_cons_def])
  >- (simp [CL_Model_eqRecMotiveTy_def, CL_Model_eqRecMotiveSpace_def,
            CL_Semantics_interp_def, eqRec_cons_indices, CL_Semantics_cons_def] >>
      irule CL_SetModel_piV_congr >> simp [] >>
      rpt strip_tac >> first_x_assum drule >> simp [])
  >- (simp [CL_Model_WellDenotedTy_def, CL_Model_eqRecMotiveTy_def,
            CL_Semantics_WellDenoted_pi, CL_Semantics_WellDenoted_bvar,
            CL_Semantics_WellDenoted_sort, CL_Semantics_interp_def,
            eqRec_cons_indices, CL_Semantics_cons_def, CL_SetModel_IsTy_piV,
            CL_SetTheory_IsTy_univ] >>
      conj_tac >- metis_tac [CL_SetTheory_IsTy_of_mem_univ] >>
      rpt strip_tac >> first_x_assum drule >> simp [CL_SetTheory_IsTy_eqv])
QED

(* Lean: ConLeche.Model.eqRecMinorTy_data  Model_BasisEq.lean:349 *)
Theorem CL_Model_eqRecMinorTy_data:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (Aset:'V) (a:'V) (M:'V) (rho:num -> 'V).
       L.Mem Aset (CL_SetTheory_univ L (psi CL_uN)) ==>
       L.Mem a Aset ==>
       L.Mem M (CL_Model_eqRecMotiveSpace L (psi CL_u1N) Aset a) ==>
       CL_Semantics_interp L (CL_Semantics_cons M (CL_Semantics_cons a (CL_Semantics_cons Aset rho)))
         (CL_Model_eqRecMinorTy psi) =
         CL_SetTheory_app L (CL_SetTheory_app L M a) (CL_SetTheory_pt L) /\
       CL_Model_WellDenotedTy L (CL_Semantics_cons M (CL_Semantics_cons a (CL_Semantics_cons Aset rho)))
         (CL_Model_eqRecMinorTy psi) /\
       L.Mem (CL_SetTheory_app L (CL_SetTheory_app L M a) (CL_SetTheory_pt L))
         (CL_SetTheory_univ L (psi CL_u1N)))
Proof
  rpt strip_tac >>
  (drule_then (qspecl_then [`psi`, `2`, `1`,
    `CL_Semantics_cons M (CL_Semantics_cons a (CL_Semantics_cons Aset rho))`]
    strip_assume_tac) CL_Model_eqReflSpine_data) >>
  fs [CL_Model_eqRecMotiveSpace_def] >>
  `L.Mem (CL_SetTheory_app L M a)
     (CL_SetModel_piV L (CL_SetTheory_eqv L a a) (\x. CL_SetTheory_univ L (psi CL_u1N)))` by
    (qspecl_then [`L`, `Aset`, `M`, `a`,
        `\b. CL_SetModel_piV L (CL_SetTheory_eqv L a b)
          (\x. CL_SetTheory_univ L (psi CL_u1N))`] mp_tac CL_SetModel_app_mem_piV >>
     simp []) >>
  `L.Mem (CL_SetTheory_app L (CL_SetTheory_app L M a) (CL_SetTheory_pt L))
     (CL_SetTheory_univ L (psi CL_u1N))` by
    (qspecl_then [`L`, `CL_SetTheory_eqv L a a`, `CL_SetTheory_app L M a`,
        `CL_SetTheory_pt L`, `\x. CL_SetTheory_univ L (psi CL_u1N)`]
        mp_tac CL_SetModel_app_mem_piV >> simp [CL_SetTheory_pt_mem_eqv_self]) >>
  simp [CL_Model_WellDenotedTy_def, CL_Model_eqRecMinorTy_def,
        CL_Semantics_WellDenoted_app, CL_Semantics_WellDenoted_bvar,
        CL_Semantics_interp_def, eqRec_cons_indices, CL_Semantics_cons_def] >>
  rpt conj_tac
  >- (irule CL_SetModel_appliesTo_of_mem_piV >> simp [] >>
      qexistsl_tac [`Aset`, `\b. CL_SetModel_piV L (CL_SetTheory_eqv L a b)
        (\x. CL_SetTheory_univ L (psi CL_u1N))`] >>
      simp [] >> metis_tac [CL_SetTheory_IsTy_of_mem_univ])
  >- (irule CL_SetModel_appliesTo_of_mem_piV >> simp [] >>
      qexistsl_tac [`CL_SetTheory_eqv L a a`, `\x. CL_SetTheory_univ L (psi CL_u1N)`] >>
      simp [CL_SetTheory_IsTy_eqv, CL_SetTheory_pt_mem_eqv_self])
  >- metis_tac [CL_SetTheory_IsTy_of_mem_univ]
QED

(* Lean: ConLeche.Model.eqRec_major_collapse  Model_BasisEq.lean:379 *)
Theorem CL_Model_eqRec_major_collapse:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(a:'V) (b:'V) (h:'V). L.Mem h (CL_SetTheory_eqv L a b) ==> a = b /\ h = CL_SetTheory_pt L)
Proof
  metis_tac [CL_SetTheory_eq_of_mem_eqv, CL_SetTheory_mem_univ_zero, CL_SetTheory_univ_zero,
             CL_SetTheory_eqv_mem_univZero]
QED

(* Lean: ConLeche.Model.eqRecRaTower  Model_BasisEq.lean:388 *)
Definition CL_Model_eqRecRaTower_def:
  (CL_Model_eqRecRaTower : (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) =
    CL_Term_Term_lam (CL_Term_Term_sort (psi CL_uN))
      (CL_Term_Term_lam (CL_Term_Term_bvar 0)
         (CL_Term_Term_lam (CL_Model_eqRecMotiveTy psi)
            (CL_Term_Term_lam (CL_Model_eqRecMinorTy psi)
               (CL_Term_Term_lam (CL_Term_Term_bvar 3)
                  (CL_Term_Term_lam (CL_Model_eqSpine psi 4 3 0) (CL_Term_Term_bvar 2))))))
End

(* Lean: ConLeche.Model.eqRecRaTower_eq  Model_BasisEq.lean:397 *)
Theorem CL_Model_eqRecRaTower_eq:
  !(psi:CL_Name -> num). CL_Model_eqRecRaTower psi = CL_Semantics_eqRecValT psi
Proof
  simp [CL_Model_eqRecRaTower_def, CL_Semantics_eqRecValT_def,
        CL_Model_eqRecMotiveTy_def, CL_Model_eqRecMinorTy_def,
        CL_Model_eqSpine_def, CL_Model_eqReflSpine_def, CL_Term_Term_mkAppN_def]
QED
