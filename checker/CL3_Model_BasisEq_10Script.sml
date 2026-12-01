Theory CL3_Model_BasisEq_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_SetModel_Ops
  CL_Semantics_Interp_1 CLT_Term_Syntax CLT_SetTheory_Derive_Pt CLT_Kernel_Name CL_SetModel_Ops_3
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Univ_1
  CLT_Semantics_WellDenoted CLT_SetTheory_Core CL_Semantics_WellDenoted_1 CLT_Model_Currency
  CLT_Verify_EnvPreds CLT_SetTheory_Derive_TypeU CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2
  CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5 CL3_Model_BasisQuot_6 CL3_Model_BasisQuot_7
  CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9 CL3_Model_BasisQuot_10 CL3_Model_BasisQuot_11
  CL3_Model_BasisQuot_12 CL3_Model_BasisQuot_13 CL3_Model_BasisQuot_14 CL3_Model_BasisQuot_15
  CL3_Model_BasisQuot_16 CL3_Model_BasisQuot_17 CL3_Model_BasisQuot_18 CL3_Model_BasisQuot_19
  CL3_Model_BasisQuot_20 CL3_Model_BasisQuot_21 CL3_Model_BasisQuot_22 CL3_Model_BasisQuot_23
  CL3_Model_BasisQuot_24 CL3_Model_BasisQuot_25 CL3_Model_BasisQuot_26 CL3_SetTheory_Derive_Univ_1
  CL3_Verify_EnvPreds_1 CL3_Model_BasisEq_1 CL3_Model_BasisEq_2 CL3_Model_BasisEq_3 CL3_Model_BasisEq_4
  CL3_Model_BasisEq_5 CL3_Model_BasisEq_6 CL3_Model_BasisEq_7 CL3_Model_BasisEq_8 CL3_Model_BasisEq_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem eqrec_wd_pi[local]:
  CL_SetTheory L /\ CL_Model_WellDenotedTy L rho A /\
  (!x. L.Mem x (CL_Semantics_interp L rho A) ==>
       CL_Model_WellDenotedTy L (CL_Semantics_cons x rho) B) ==>
  CL_Model_WellDenotedTy L rho (CL_Term_Term_pi A B)
Proof
  simp [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_def,
        CL_Semantics_interp_def, CL_SetModel_IsTy_piV] >> metis_tac []
QED

Theorem eqrec_cons_index[local]:
  CL_Semantics_cons x rho n = if n = 0 then x else rho (n - 1)
Proof
  Cases_on `n` >> simp [CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.eqRecTy_wellDenoted  Model_BasisEq.lean:1070 *)
Theorem CL_Model_eqRecTy_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Model_WellDenotedTy L rho (CL_Model_eqRecTy psi))
Proof
  rpt strip_tac >> rewrite_tac [CL_Model_eqRecTy_def] >>
  match_mp_tac eqrec_wd_pi >> simp [] >> conj_tac
  >- simp [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_def,
           CL_Semantics_interp_def, CL_SetTheory_IsTy_univ] >>
  simp [CL_Semantics_interp_def] >> qx_gen_tac `aset` >> strip_tac >>
  match_mp_tac eqrec_wd_pi >> simp [] >> conj_tac
  >- (simp [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_def,
            CL_Semantics_interp_def, CL_Semantics_cons_def] >>
      metis_tac [CL_SetTheory_IsTy_of_mem_univ]) >>
  simp [CL_Semantics_interp_def, CL_Semantics_cons_def] >>
  qx_gen_tac `a` >> strip_tac >>
  qspecl_then [`psi`, `aset`, `a`, `rho`] mp_tac
    (MATCH_MP CL_Model_eqRecMotiveTy_data (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  simp [] >> strip_tac >>
  match_mp_tac eqrec_wd_pi >> simp [] >>
  qx_gen_tac `mot` >> strip_tac >>
  qspecl_then [`psi`, `aset`, `a`, `mot`, `rho`] mp_tac
    (MATCH_MP CL_Model_eqRecMinorTy_data (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  simp [] >> strip_tac >>
  match_mp_tac eqrec_wd_pi >> simp [] >> qx_gen_tac `mn` >> strip_tac >>
  match_mp_tac eqrec_wd_pi >> simp [] >> conj_tac
  >- (simp [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_def,
            CL_Semantics_interp_def, eqrec_cons_index] >>
      metis_tac [CL_SetTheory_IsTy_of_mem_univ]) >>
  simp [CL_Semantics_interp_def, eqrec_cons_index] >>
  qx_gen_tac `bb` >> strip_tac >>
  qspecl_then [`psi`, `4`, `3`, `0`,
    `CL_Semantics_cons bb (CL_Semantics_cons mn
      (CL_Semantics_cons mot (CL_Semantics_cons a (CL_Semantics_cons aset rho))))`,
    `aset`, `a`, `bb`] mp_tac
    (MATCH_MP CL_Model_eqSpine_interp (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  simp [eqrec_cons_index] >> strip_tac >>
  match_mp_tac eqrec_wd_pi >> simp [] >> conj_tac
  >- simp [CL_Model_WellDenotedTy_def, CL_SetTheory_IsTy_eqv] >>
  qx_gen_tac `hh` >> strip_tac >>
  qpat_x_assum `L.Mem mot (CL_Model_eqRecMotiveSpace L _ aset a)`
    (assume_tac o REWRITE_RULE [CL_Model_eqRecMotiveSpace_def]) >>
  `L.Mem (CL_SetTheory_app L mot bb)
    (CL_SetModel_piV L (CL_SetTheory_eqv L a bb)
       (\h. CL_SetTheory_univ L (psi CL_u1N)))` by
    (qspecl_then [`L`, `aset`, `mot`, `bb`,
      `\b. CL_SetModel_piV L (CL_SetTheory_eqv L a b)
            (\h. CL_SetTheory_univ L (psi CL_u1N))`]
      mp_tac CL_SetModel_app_mem_piV >> simp []) >>
  simp [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_def,
        CL_Semantics_interp_def, eqrec_cons_index] >>
  rpt conj_tac
  >- (qspecl_then [`L`, `aset`, `mot`, `bb`,
        `\b. CL_SetModel_piV L (CL_SetTheory_eqv L a b)
              (\h. CL_SetTheory_univ L (psi CL_u1N))`]
        mp_tac CL_SetModel_appliesTo_of_mem_piV >>
      simp [] >> metis_tac [CL_SetTheory_IsTy_of_mem_univ])
  >- (qspecl_then [`L`, `CL_SetTheory_eqv L a bb`, `CL_SetTheory_app L mot bb`,
        `hh`, `\h. CL_SetTheory_univ L (psi CL_u1N)`]
        mp_tac CL_SetModel_appliesTo_of_mem_piV >> simp [CL_SetTheory_IsTy_eqv]) >>
  qspecl_then [`L`, `CL_SetTheory_eqv L a bb`, `CL_SetTheory_app L mot bb`,
    `hh`, `\h. CL_SetTheory_univ L (psi CL_u1N)`]
    mp_tac CL_SetModel_app_mem_piV >>
  simp [] >> metis_tac [CL_SetTheory_IsTy_of_mem_univ]
QED
