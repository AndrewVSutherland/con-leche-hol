Theory CL3_Model_AxiomMem_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_StdAxioms CLT_Kernel_Basis_Names CLT_Kernel_Basis_Builder
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_SetModel_Ops CLT_SetTheory_Core
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Univ CLT_Term_Syntax
  CLT_Verify_Denote CLT_Verify_EnvPreds CLT_Model_Env_EnvModel CLT_SetModel_Value CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Verify_Denote_1 CL_Verify_EnvWF_1 CLT_Kernel_ExprOps
  CL_Semantics_Interp_1 CLT_Kernel_Level CL3_Kernel_StdAxioms_1 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_NatEqs_1
  CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6
  CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11
  CL3_Model_AxiomMem_1 CL3_Model_AxiomMem_2 CL3_Model_AxiomMem_3 CL3_Model_AxiomMem_4 CL3_Model_AxiomMem_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem axmem6_find_type:
  !L env m ds n ci psi ty rho.
  CL_Model_EnvModelM L env m ds ==>
  CL_Env_findQ env n = SOME ci ==>
  CL_Verify_denote m env psi 0 (CL_ConstantInfo_toConstantVal ci).type = SOME ty ==>
  L.Mem (CL_Semantics_interp L rho (m n psi)) (CL_Semantics_interp L rho ty)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >>
  drule CL_Env_findQ_mem >> strip_tac >>
  drule CL_Env_findQ_name >> strip_tac >>
  fs [CL_Model_EnvModelM_def] >> metis_tac []
QED

Theorem axmem6_cons_one:
  !x rho. CL_Semantics_cons x rho 1 = rho 0
Proof
  SIMP_TAC pure_ss [numLib.num_CONV ``1:num``, CL_Semantics_cons_def] >> simp []
QED

(* Lean: ConLeche.Model.nonemptyVal_app_mem  Model_AxiomMem.lean:394 *)
Theorem CL_Model_nonemptyVal_app_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(cvN:CL_ConstantVal) (capsN:CL_IndCaps).
          CL_Env_findQ env CL_nonemptyName = SOME (CL_ConstantInfo_indInfo cvN capsN) ==>
          cvN.type = (CL_ConstantInfo_toConstantVal CL_nonemptyA).type ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V) (A:'V).
             L.Mem A (CL_SetTheory_univ L (psi CL_uN)) ==>
             L.Mem (CL_SetTheory_app L (CL_Semantics_interp L rho (FST mp CL_nonemptyName psi)) A)
               (CL_SetTheory_univ L 0))))
Proof
  rpt strip_tac >>
  drule CL_Model_nonempty_shapeS >> strip_tac >>
  `CL_Verify_denote (FST mp) env psi 0
       (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_indInfo cvN capsN)).type =
     SOME (CL_Term_Term_pi (CL_Term_Term_sort (psi CL_uN)) (CL_Term_Term_sort 0))` by
    simp [CL_ConstantInfo_toConstantVal_def, CL_Verify_denote_forallE,
          CL_Verify_denote_sort, CL_Expr_instantiate1_def, CL_Level_eval_def] >>
  qspecl_then [`L`, `env`, `FST mp`, `SND mp`, `CL_nonemptyName`,
               `CL_ConstantInfo_indInfo cvN capsN`, `psi`,
               `CL_Term_Term_pi (CL_Term_Term_sort (psi CL_uN)) (CL_Term_Term_sort 0)`,
               `rho`] mp_tac axmem6_find_type >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  drule CL_Model_app_mem_pi >> disch_then drule >>
  simp [CL_Semantics_interp_sort] >> disch_then irule >> simp []
QED

(* Lean: ConLeche.Model.nonemptyIntroVal_app₂_memP  Model_AxiomMem.lean:415 *)
Theorem CL_Model_nonemptyIntroVal_app2_memP:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(cvN:CL_ConstantVal) (capsN:CL_IndCaps) (cvNi:CL_ConstantVal) (Ti:CL_Name).
          CL_Env_findQ env CL_nonemptyName = SOME (CL_ConstantInfo_indInfo cvN capsN) ==>
          cvN.levelParams = (CL_ConstantInfo_toConstantVal CL_nonemptyA).levelParams ==>
          CL_Env_findQ env CL_nonemptyIntroName = SOME (CL_ConstantInfo_ctorInfo cvNi 1 1 Ti) ==>
          cvNi.type = (CL_ConstantInfo_toConstantVal CL_nonemptyIntroA).type ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V) (A:'V) (a:'V).
             L.Mem A (CL_SetTheory_univ L (psi CL_uN)) ==>
             L.Mem a A ==>
             L.Mem
               (CL_SetTheory_app L
                  (CL_SetTheory_app L (CL_Semantics_interp L rho (FST mp CL_nonemptyIntroName psi)) A)
                  a)
               (CL_SetTheory_app L (CL_Semantics_interp L rho (FST mp CL_nonemptyName psi)) A))))
Proof
  rpt strip_tac >>
  drule CL_Model_nonemptyIntro_shapeS >> strip_tac >>
  `!d. CL_Verify_denote (FST mp) env psi d
          (CL_Expr_const CL_nonemptyName [CL_Level_param CL_uN]) =
        SOME (FST mp CL_nonemptyName psi)` by
    (gen_tac >> irule CL_Model_denote_selfParam_constS >>
     qexists_tac `CL_ConstantInfo_indInfo cvN capsN` >>
     simp [CL_ConstantInfo_toConstantVal_def, CL_nonemptyA_def,
           CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def]) >>
  `CL_Verify_denote (FST mp) env psi 0
       (CL_ConstantInfo_toConstantVal (CL_ConstantInfo_ctorInfo cvNi 1 1 Ti)).type =
     SOME (CL_Term_Term_pi (CL_Term_Term_sort (psi CL_uN))
             (CL_Term_Term_pi (CL_Term_Term_bvar 0)
               (CL_Term_Term_app (FST mp CL_nonemptyName psi) (CL_Term_Term_bvar 1))))` by
    simp [CL_ConstantInfo_toConstantVal_def, CL_Verify_denote_forallE,
          CL_Verify_denote_sort, CL_Verify_denote_app, CL_Verify_denote_fvar,
          CL_Expr_instantiate1_def, CL_Level_eval_def] >>
  qspecl_then [`L`, `env`, `FST mp`, `SND mp`, `CL_nonemptyIntroName`,
               `CL_ConstantInfo_ctorInfo cvNi 1 1 Ti`, `psi`,
               `CL_Term_Term_pi (CL_Term_Term_sort (psi CL_uN))
                  (CL_Term_Term_pi (CL_Term_Term_bvar 0)
                    (CL_Term_Term_app (FST mp CL_nonemptyName psi) (CL_Term_Term_bvar 1)))`,
               `rho`] mp_tac axmem6_find_type >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `L.Mem (CL_SetTheory_app L (CL_Semantics_interp L rho (FST mp CL_nonemptyIntroName psi)) A)
       (CL_Semantics_interp L (CL_Semantics_cons A rho)
          (CL_Term_Term_pi (CL_Term_Term_bvar 0)
             (CL_Term_Term_app (FST mp CL_nonemptyName psi) (CL_Term_Term_bvar 1))))` by
    (drule CL_Model_app_mem_pi >>
     disch_then (qspecl_then [`rho`, `CL_Term_Term_sort (psi CL_uN)`,
          `CL_Term_Term_pi (CL_Term_Term_bvar 0)
             (CL_Term_Term_app (FST mp CL_nonemptyName psi) (CL_Term_Term_bvar 1))`,
          `CL_Semantics_interp L rho (FST mp CL_nonemptyIntroName psi)`, `A`] mp_tac) >>
     simp [CL_Semantics_interp_sort]) >>
  `CL_Semantics_interp L (CL_Semantics_cons a (CL_Semantics_cons A rho))
       (FST mp CL_nonemptyName psi) =
     CL_Semantics_interp L rho (FST mp CL_nonemptyName psi)` by
    (drule CL_Model_acval_interp_closed >> disch_then drule >>
     disch_then (qspecl_then [`CL_nonemptyName`, `psi`,
                        `CL_Semantics_cons a (CL_Semantics_cons A rho)`, `rho`] ACCEPT_TAC)) >>
  drule CL_Model_app_mem_pi >>
  disch_then (qspecl_then [`CL_Semantics_cons A rho`, `CL_Term_Term_bvar 0`,
      `CL_Term_Term_app (FST mp CL_nonemptyName psi) (CL_Term_Term_bvar 1)`,
      `CL_SetTheory_app L (CL_Semantics_interp L rho (FST mp CL_nonemptyIntroName psi)) A`,
      `a`] mp_tac) >>
  simp [CL_Semantics_interp_app, CL_Semantics_interp_bvar, CL_Semantics_cons_def,
        axmem6_cons_one]
QED
