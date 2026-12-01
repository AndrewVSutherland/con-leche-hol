Theory CL3_Model_BasisEq_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CL_Semantics_Interp_1 CLT_Semantics_WellDenoted CL_SetModel_Ops_3
  CLT_SetModel_Ops CLT_SetTheory_Core CLT_Model_Currency CLT_Verify_EnvPreds CL3_Verify_EnvPreds_1
  CL3_Model_EqTower_1 CL3_Semantics_EqTower_1 CL3_Model_BasisEq_1 CL3_Model_BasisEq_2 CL3_Model_BasisEq_3
  CL3_Model_BasisEq_4 CL3_Model_BasisEq_5 CL3_Model_BasisEq_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem eqrec_cons_nonzero[local]:
  !x rho n. n <> 0 ==> CL_Semantics_cons x rho n = rho (PRE n)
Proof
  rpt gen_tac >> Cases_on `n` >> simp [CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.eqRecRaTower_app₆  Model_BasisEq.lean:769 *)
Theorem CL_Model_eqRecRaTower_app6:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V) (Aset:'V) (a:'V) (M:'V) (mn:'V) (bb:'V) (h:'V).
       L.Mem Aset (CL_SetTheory_univ L (psi CL_uN)) ==>
       L.Mem a Aset ==>
       L.Mem M (CL_Model_eqRecMotiveSpace L (psi CL_u1N) Aset a) ==>
       L.Mem mn (CL_SetTheory_app L (CL_SetTheory_app L M a) (CL_SetTheory_pt L)) ==>
       L.Mem bb Aset ==>
       L.Mem h (CL_SetTheory_eqv L a bb) ==>
       CL_SetTheory_app L
         (CL_SetTheory_app L
            (CL_SetTheory_app L
               (CL_SetTheory_app L
                  (CL_SetTheory_app L
                     (CL_SetTheory_app L (CL_Semantics_interp L rho (CL_Model_eqRecRaTower psi)) Aset)
                     a)
                  M)
               mn)
            bb)
         h =
         mn)
Proof
  rpt strip_tac >>
  `CL_Semantics_interp L (CL_Semantics_cons a (CL_Semantics_cons Aset rho))
     (CL_Model_eqRecMotiveTy psi) = CL_Model_eqRecMotiveSpace L (psi CL_u1N) Aset a` by
    (mp_tac (Q.SPECL [`psi`, `Aset`, `a`, `rho`]
      (MATCH_MP CL_Model_eqRecMotiveTy_data (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >> simp []) >>
  `CL_Semantics_interp L (CL_Semantics_cons M (CL_Semantics_cons a (CL_Semantics_cons Aset rho)))
     (CL_Model_eqRecMinorTy psi) = CL_SetTheory_app L (CL_SetTheory_app L M a) (CL_SetTheory_pt L)` by
    (mp_tac (Q.SPECL [`psi`, `Aset`, `a`, `M`, `rho`]
      (MATCH_MP CL_Model_eqRecMinorTy_data (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >> simp []) >>
  `CL_Semantics_interp L
     (CL_Semantics_cons bb (CL_Semantics_cons mn (CL_Semantics_cons M
       (CL_Semantics_cons a (CL_Semantics_cons Aset rho)))))
     (CL_Model_eqSpine psi 4 3 0) = CL_SetTheory_eqv L a bb` by
    (mp_tac (Q.SPECL [`psi`, `4`, `3`, `0`,
       `CL_Semantics_cons bb (CL_Semantics_cons mn (CL_Semantics_cons M
         (CL_Semantics_cons a (CL_Semantics_cons Aset rho))))`, `Aset`, `a`, `bb`]
      (MATCH_MP CL_Model_eqSpine_interp (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
      simp [CL_Semantics_cons_def, eqrec_cons_nonzero]) >>
  asm_simp_tac (srw_ss()) [CL_Model_eqRecRaTower_def, CL_Semantics_interp_def,
    CL_SetModel_app_lamV, CL_Semantics_cons_def, eqrec_cons_nonzero]
QED

(* Lean: ConLeche.Model.eqRecRa_app₄  Model_BasisEq.lean:798 *)
Theorem CL_Model_eqRecRa_app4:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V) (Aset:'V) (a:'V) (M:'V) (mn:'V).
       L.Mem Aset (CL_SetTheory_univ L (psi CL_uN)) ==>
       L.Mem a Aset ==>
       L.Mem M (CL_Model_eqRecMotiveSpace L (psi CL_u1N) Aset a) ==>
       L.Mem mn (CL_SetTheory_app L (CL_SetTheory_app L M a) (CL_SetTheory_pt L)) ==>
       CL_SetTheory_app L
         (CL_SetTheory_app L
            (CL_SetTheory_app L (CL_SetTheory_app L (CL_Semantics_interp L rho (CL_Model_eqRecRa psi)) Aset)
               a)
            M)
         mn =
         mn)
Proof
  rpt strip_tac >>
  `CL_Semantics_interp L (CL_Semantics_cons a (CL_Semantics_cons Aset rho))
     (CL_Model_eqRecMotiveTy psi) = CL_Model_eqRecMotiveSpace L (psi CL_u1N) Aset a` by
    (mp_tac (Q.SPECL [`psi`, `Aset`, `a`, `rho`]
      (MATCH_MP CL_Model_eqRecMotiveTy_data (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >> simp []) >>
  `CL_Semantics_interp L (CL_Semantics_cons M (CL_Semantics_cons a (CL_Semantics_cons Aset rho)))
     (CL_Model_eqRecMinorTy psi) = CL_SetTheory_app L (CL_SetTheory_app L M a) (CL_SetTheory_pt L)` by
    (mp_tac (Q.SPECL [`psi`, `Aset`, `a`, `M`, `rho`]
      (MATCH_MP CL_Model_eqRecMinorTy_data (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >> simp []) >>
  asm_simp_tac (srw_ss()) [CL_Model_eqRecRa_def, CL_Semantics_interp_def,
    CL_SetModel_app_lamV, CL_Semantics_cons_def, eqrec_cons_nonzero]
QED

(* Lean: ConLeche.Model.eqRecValT_congr  Model_BasisEq.lean:818 *)
Theorem CL_Model_eqRecValT_congr:
  !(psi1:CL_Name -> num) (psi2:CL_Name -> num).
    psi1 CL_uN = psi2 CL_uN ==>
    psi1 CL_u1N = psi2 CL_u1N ==>
    CL_Semantics_eqRecValT psi1 = CL_Semantics_eqRecValT psi2
Proof
  rpt strip_tac >>
  `CL_Semantics_eqValT psi1 = CL_Semantics_eqValT psi2` by
    metis_tac [CL_Model_eqValT_congr] >>
  `CL_Semantics_eqReflValT psi1 = CL_Semantics_eqReflValT psi2` by
    metis_tac [CL_Model_eqReflValT_congr] >>
  asm_simp_tac (srw_ss()) [CL_Semantics_eqRecValT_def]
QED
