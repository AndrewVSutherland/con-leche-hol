Theory CL3_Model_AxiomMem_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Denote_1 CL_Verify_EnvWF_1 CLT_Kernel_Env CLT_Term_Syntax CLT3_Kernel_StdAxioms CL_SetModel_Ops_3
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Kernel_ExprOps CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CL_Semantics_Interp_1 CL_SetTheory_Derive_Univ_1 CLT_SetModel_Ops
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_SetTheory_Derive_Empty CLT_Verify_EnvPreds CLT_Verify_Denote
  CL_SetTheory_Derive_Empty_1 CLT_SetTheory_Derive_TypeU CL3_SetTheory_Derive_Univ_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_NatEqs_1
  CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6
  CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11
  CL3_Model_AxiomMem_1 CL3_Model_AxiomMem_2 CL3_Model_AxiomMem_3 CL3_Model_AxiomMem_4 CL3_Model_AxiomMem_5
  CL3_Model_AxiomMem_6 CLT_Kernel_Basis_Builder CLT_Kernel_Level
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.nonemptyVal_forces  Model_AxiomMem.lean:457 *)
Theorem CL_Model_nonemptyVal_forces:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (isK:bool) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(cvN:CL_ConstantVal) (capsN:CL_IndCaps) (cvNi:CL_ConstantVal) (cvNr:CL_ConstantVal) (Ti:CL_Name) (mI:num) (rP:num) (rulesN:CL_RecRule list).
          CL_Env_findQ env CL_nonemptyName = SOME (CL_ConstantInfo_indInfo cvN capsN) ==>
          cvN.levelParams = (CL_ConstantInfo_toConstantVal CL_nonemptyA).levelParams ==>
          CL_Env_findQ env CL_nonemptyIntroName = SOME (CL_ConstantInfo_ctorInfo cvNi 1 1 Ti) ==>
          cvNi.levelParams = (CL_ConstantInfo_toConstantVal CL_nonemptyIntroA).levelParams ==>
          CL_Env_findQ env CL_nonemptyRecName = SOME (CL_ConstantInfo_recInfo cvNr mI rP isK rulesN) ==>
          cvNr.type = (CL_ConstantInfo_toConstantVal CL_nonemptyRecA).type ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V) (A:'V) (h:'V).
             L.Mem A (CL_SetTheory_univ L (psi CL_uN)) ==>
             L.Mem h (CL_SetTheory_app L (CL_Semantics_interp L rho (FST mp CL_nonemptyName psi)) A) ==>
             (?(x:'V). L.Mem x A))))
Proof
  rpt strip_tac >> CCONTR_TAC >> fs [] >>
  `cvN.levelParams = [CL_uN] /\ cvNi.levelParams = [CL_uN]` by
    fs [CL_nonemptyA_def, CL_nonemptyIntroA_def, CL_ConstantInfo_toConstantVal_def,
        CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def] >>
  `!d. CL_Verify_denote (FST mp) env psi d
          (CL_Expr_const CL_nonemptyName [CL_Level_param CL_uN]) =
        SOME (FST mp CL_nonemptyName psi)` by
    (gen_tac >> irule CL_Model_denote_selfParam_constS >>
     qexists_tac `CL_ConstantInfo_indInfo cvN capsN` >>
     simp [CL_ConstantInfo_toConstantVal_def]) >>
  `!d. CL_Verify_denote (FST mp) env psi d
          (CL_Expr_const CL_nonemptyIntroName [CL_Level_param CL_uN]) =
        SOME (FST mp CL_nonemptyIntroName psi)` by
    (gen_tac >> irule CL_Model_denote_selfParam_constS >>
     qexists_tac `CL_ConstantInfo_ctorInfo cvNi 1 1 Ti` >>
     simp [CL_ConstantInfo_toConstantVal_def]) >>
  qabbrev_tac `motTy = CL_Term_Term_pi
    (CL_Term_Term_app (FST mp CL_nonemptyName psi) (CL_Term_Term_bvar 0))
    (CL_Term_Term_sort 0)` >>
  qabbrev_tac `minorTy = CL_Term_Term_pi (CL_Term_Term_bvar 1)
     (CL_Term_Term_app (CL_Term_Term_bvar 1)
       (CL_Term_Term_app
         (CL_Term_Term_app (FST mp CL_nonemptyIntroName psi) (CL_Term_Term_bvar 2))
         (CL_Term_Term_bvar 0)))` >>
  qabbrev_tac `majorTy = CL_Term_Term_app (FST mp CL_nonemptyName psi)
                                          (CL_Term_Term_bvar 2)` >>
  qabbrev_tac `resTy = CL_Term_Term_app (CL_Term_Term_bvar 2) (CL_Term_Term_bvar 0)` >>
  qabbrev_tac `recTy = CL_Term_Term_pi (CL_Term_Term_sort (psi CL_uN))
    (CL_Term_Term_pi motTy (CL_Term_Term_pi minorTy (CL_Term_Term_pi majorTy resTy)))` >>
  `CL_Verify_denote (FST mp) env psi 0 cvNr.type = SOME recTy` by
    (qpat_x_assum `cvNr.type = _` (mp_tac o MATCH_MP CL_Model_nonemptyRec_shapeS) >>
     disch_then (fn th => asm_simp_tac (srw_ss() ++ numSimps.REDUCE_ss)
       [th, CL_Verify_denote_forallE, CL_Verify_denote_sort, CL_Verify_denote_app,
        CL_Verify_denote_fvar, CL_Expr_instantiate1_def, CL_Level_eval_def,
        markerTheory.Abbrev_def])) >>
  `L.Mem (CL_Semantics_interp L rho (FST mp CL_nonemptyRecName psi))
         (CL_Semantics_interp L rho recTy)` by
    (qpat_x_assum `CL_Env_findQ env CL_nonemptyRecName = _`
       (fn th => assume_tac (MATCH_MP CL_Env_findQ_mem th) >>
                 assume_tac (MATCH_MP CL_Env_findQ_name th)) >>
     qpat_x_assum `CL_Model_EnvModelM _ _ _ _`
       (mp_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
        REWRITE_RULE [CL_Model_EnvModelM_def]) >>
     disch_then (qspec_then `CL_ConstantInfo_recInfo cvNr mI rP isK rulesN` mp_tac) >>
     simp [CL_ConstantInfo_toConstantVal_def] >>
     metis_tac []) >>
  `!r. CL_Semantics_interp L r (FST mp CL_nonemptyName psi) =
       CL_Semantics_interp L rho (FST mp CL_nonemptyName psi)` by
     (gen_tac >> irule CL_Model_acval_interp_closed >> metis_tac []) >>
  qabbrev_tac `D = CL_SetTheory_app L (CL_Semantics_interp L rho (FST mp CL_nonemptyName psi)) A` >>
  qabbrev_tac `MM = CL_SetModel_lamV L D (\x. CL_SetTheory_empty L)` >>
  qabbrev_tac `Min = CL_SetModel_lamV L A (\x. CL_SetTheory_empty L)` >>
  `L.Mem A (CL_Semantics_interp L rho (CL_Term_Term_sort (psi CL_uN)))` by
    simp [CL_Semantics_interp_def] >>
  `L.Mem MM (CL_Semantics_interp L (CL_Semantics_cons A rho) motTy)` by
    (qunabbrev_tac `motTy` >> qunabbrev_tac `MM` >> qunabbrev_tac `D` >>
     simp [CL_Semantics_interp_def, CL_Semantics_cons_def] >>
     irule CL_SetModel_lamV_mem >> simp [CL_SetTheory_empty_mem_univ, CL_SetTheory_IsTy_univ]) >>
  `L.Mem Min (CL_Semantics_interp L (CL_Semantics_cons MM (CL_Semantics_cons A rho)) minorTy)` by
    (qunabbrev_tac `minorTy` >> qunabbrev_tac `Min` >>
     REWRITE_TAC [CL_Semantics_interp_def, ONE, TWO, CL_Semantics_cons_def] >>
     irule CL_SetModel_lamV_mem >> simp [] >> rpt strip_tac >> res_tac) >>
  `L.Mem h (CL_Semantics_interp L
     (CL_Semantics_cons Min (CL_Semantics_cons MM (CL_Semantics_cons A rho))) majorTy)` by
    (qunabbrev_tac `majorTy` >> qunabbrev_tac `D` >>
     REWRITE_TAC [CL_Semantics_interp_def, ONE, TWO, CL_Semantics_cons_def] >> simp []) >>
  qunabbrev_tac `recTy` >>
  qpat_x_assum `L.Mem (CL_Semantics_interp L rho (FST mp CL_nonemptyRecName psi)) _`
    (mp_tac o MATCH_MP (MATCH_MP CL_Model_app_mem_pi (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
  disch_then (qspec_then `A` mp_tac) >> simp [] >>
  disch_then (mp_tac o MATCH_MP (MATCH_MP CL_Model_app_mem_pi (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
  disch_then (qspec_then `MM` mp_tac) >> simp [] >>
  disch_then (mp_tac o MATCH_MP (MATCH_MP CL_Model_app_mem_pi (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
  disch_then (qspec_then `Min` mp_tac) >> simp [] >>
  disch_then (mp_tac o MATCH_MP (MATCH_MP CL_Model_app_mem_pi (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
  disch_then (qspec_then `h` mp_tac) >> simp [] >>
  qunabbrev_tac `resTy` >> qunabbrev_tac `MM` >>
  REWRITE_TAC [CL_Semantics_interp_def, ONE, TWO, CL_Semantics_cons_def] >>
  simp [CL_SetModel_app_lamV, CL_SetTheory_not_mem_empty]
QED
