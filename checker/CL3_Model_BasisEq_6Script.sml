Theory CL3_Model_BasisEq_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core
  CLT_SetModel_Ops CLT_Term_Syntax CLT_Kernel_Name CL_SetModel_Ops_3 CLT_Semantics_Interp
  CL_SetTheory_Derive_Univ_1 CL_Semantics_Interp_1 CLT_Semantics_WellDenoted CLT_Model_Currency
  CLT_Verify_EnvPreds CLT_SetTheory_Derive_TypeU CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2
  CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6 CL3_Model_BasisQuot_7
  CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9 CL3_Model_BasisQuot_10 CL3_Model_BasisQuot_11
  CL3_Model_BasisQuot_12 CL3_Model_BasisQuot_13 CL3_Model_BasisQuot_14 CL3_Model_BasisQuot_15
  CL3_Model_BasisQuot_16 CL3_Model_BasisQuot_17 CL3_Model_BasisQuot_18 CL3_Model_BasisQuot_19
  CL3_Model_BasisQuot_20 CL3_Model_BasisQuot_21 CL3_Model_BasisQuot_22 CL3_Model_BasisQuot_23
  CL3_Model_BasisQuot_24 CL3_Model_BasisQuot_25 CL3_Model_BasisQuot_26 CL3_Verify_EnvPreds_1
  CL3_Model_BasisEq_1 CL3_Model_BasisEq_2 CL3_Model_BasisEq_3 CL3_Model_BasisEq_4 CL3_Model_BasisEq_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.eqRecRaSpace  Model_BasisEq.lean:680 *)
Definition CL_Model_eqRecRaSpace_def:
  (CL_Model_eqRecRaSpace : 'V CL_SetTheory_ops -> num -> num -> 'V) (L:'V CL_SetTheory_ops) (u:num) (u1:num) =
    CL_SetModel_piV L (CL_SetTheory_univ L u)
      (\(Aset:'V).
         CL_SetModel_piV L Aset
           (\(a:'V).
              CL_SetModel_piV L (CL_Model_eqRecMotiveSpace L u1 Aset a)
                (\(M:'V).
                   CL_SetModel_piV L (CL_SetTheory_app L (CL_SetTheory_app L M a) (CL_SetTheory_pt L))
                     (\(x:'V). CL_SetTheory_app L (CL_SetTheory_app L M a) (CL_SetTheory_pt L)))))
End

Theorem eqRecRa_lam[local]:
  !L rho Aa bd D FF.
    CL_SetTheory L /\
    CL_Semantics_interp L rho Aa = D /\
    CL_Model_WellDenotedTy L rho Aa /\
    (!x. L.Mem x D ==>
       CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) bd /\
       L.Mem (CL_Semantics_interp L (CL_Semantics_cons x rho) bd) (FF x)) /\
    (!x. L.Mem x D ==> CL_SetTheory_IsTy L (FF x)) ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_lam Aa bd) /\
    L.Mem (CL_Semantics_interp L rho (CL_Term_Term_lam Aa bd))
      (CL_SetModel_piV L D FF)
Proof
  rpt gen_tac >> simp [CL_Model_WellDenotedTy_def] >> strip_tac >>
  drule CL_Model_WellDenoted_lam_piV >>
  disch_then (qspecl_then [`rho`, `Aa`, `bd`, `FF`] mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.eqRecRa_data  Model_BasisEq.lean:687 *)
Theorem CL_Model_eqRecRa_data:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V).
       CL_Semantics_WellDenoted L rho (CL_Model_eqRecRa psi) /\
       L.Mem (CL_Semantics_interp L rho (CL_Model_eqRecRa psi))
         (CL_Model_eqRecRaSpace L (psi CL_uN) (psi CL_u1N)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  rewrite_tac [CL_Model_eqRecRa_def, CL_Model_eqRecRaSpace_def] >>
  irule eqRecRa_lam >> simp [CL_Semantics_interp_sort, CL_SetModel_IsTy_piV] >>
  conj_tac
  >~ [`CL_Model_WellDenotedTy _ _ (CL_Term_Term_sort _)`]
  >- simp [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_def,
           CL_Semantics_interp_sort, CL_SetTheory_IsTy_univ] >>
  qx_gen_tac `Aset` >> disch_tac >> irule eqRecRa_lam >>
  simp [CL_Semantics_interp_bvar, CL_Semantics_cons_def, CL_SetModel_IsTy_piV] >>
  conj_tac
  >~ [`CL_Model_WellDenotedTy _ _ (CL_Term_Term_bvar _)`]
  >- (simp [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_def,
            CL_Semantics_interp_bvar, CL_Semantics_cons_def] >>
      metis_tac [CL_SetTheory_IsTy_of_mem_univ]) >>
  qx_gen_tac `a` >> disch_tac >>
  drule CL_Model_eqRecMotiveTy_data >>
  disch_then (qspecl_then [`psi`, `Aset`, `a`, `rho`] mp_tac) >>
  simp [] >> strip_tac >> irule eqRecRa_lam >>
  simp [CL_SetModel_IsTy_piV] >> qx_gen_tac `M` >> disch_tac >>
  drule CL_Model_eqRecMinorTy_data >>
  disch_then (qspecl_then [`psi`, `Aset`, `a`, `M`, `rho`] mp_tac) >>
  simp [] >> strip_tac >> irule eqRecRa_lam >>
  simp [CL_Semantics_WellDenoted_def, CL_Semantics_interp_bvar, CL_Semantics_cons_def] >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ]
QED
