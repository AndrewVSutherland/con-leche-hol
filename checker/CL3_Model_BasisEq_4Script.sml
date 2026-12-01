Theory CL3_Model_BasisEq_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Basis_Eq CLT_Kernel_Basis_Names CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Env_Laws
  CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_SetModel_Ops CLT_SetTheory_Core
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Univ CLT_Term_Syntax
  CLT_Verify_Denote CLT_Verify_EnvPreds CLT3_Kernel_Env CLT_Verify_EnvWF CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Derive_Univ_1
  CL_Semantics_Interp_1 CLT_SetTheory_Derive_TypeU CL3_Semantics_BasisRules_1 CL3_Semantics_EqTower_1
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Verify_EnvPreds_1 CL3_Model_Cover_1
  CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_Decl_1
  CL3_Model_BasisQuot_1 CL3_Model_BasisQuot_2 CL3_Model_BasisQuot_3 CL3_Model_BasisQuot_4 CL3_Model_BasisQuot_5
  CL3_Model_BasisQuot_6 CL3_Model_BasisQuot_7 CL3_Model_BasisQuot_8 CL3_Model_BasisQuot_9
  CL3_Model_BasisQuot_10 CL3_Model_BasisQuot_11 CL3_Model_BasisQuot_12 CL3_Model_BasisQuot_13
  CL3_Model_BasisQuot_14 CL3_Model_BasisQuot_15 CL3_Model_BasisQuot_16 CL3_Model_BasisQuot_17
  CL3_Model_BasisQuot_18 CL3_Model_BasisQuot_19 CL3_Model_BasisQuot_20 CL3_Model_BasisQuot_21
  CL3_Model_BasisQuot_22 CL3_Model_BasisQuot_23 CL3_Model_BasisQuot_24 CL3_Model_BasisQuot_25
  CL3_Model_BasisQuot_26 CL3_SetTheory_Derive_Univ_1 CL3_Model_BasisEq_1 CL3_Model_BasisEq_2
  CL3_Model_BasisEq_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Compare each lambda directly with the matching Pi in the declared type. *)
Theorem eqRec_lam_pi_step[local]:
  !L rho A b B. CL_SetTheory L ==>
    CL_Model_WellDenotedTy L rho A /\
    (!x. L.Mem x (CL_Semantics_interp L rho A) ==>
       (CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) b /\
        L.Mem (CL_Semantics_interp L (CL_Semantics_cons x rho) b)
              (CL_Semantics_interp L (CL_Semantics_cons x rho) B)) /\
       CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_cons x rho) B)) ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_lam A b) /\
    L.Mem (CL_Semantics_interp L rho (CL_Term_Term_lam A b))
          (CL_Semantics_interp L rho (CL_Term_Term_pi A B))
Proof
  rpt gen_tac >> disch_tac >> strip_tac >>
  asm_simp_tac bool_ss [CL_Semantics_interp_pi] >>
  drule_then (qspecl_then [`rho`, `A`, `b`,
    `\x. CL_Semantics_interp L (CL_Semantics_cons x rho) B`] match_mp_tac)
    CL_Model_WellDenoted_lam_piV >>
  fs [CL_Model_WellDenotedTy_def] >> metis_tac []
QED

Theorem eqRec_cons_indices[local]:
  CL_Semantics_cons x rho 0 = x /\
  CL_Semantics_cons x rho 1 = rho 0 /\
  CL_Semantics_cons x rho 2 = rho 1 /\
  CL_Semantics_cons x rho 3 = rho 2 /\
  CL_Semantics_cons x rho 4 = rho 3
Proof
  REWRITE_TAC [numLib.num_CONV ``1``, numLib.num_CONV ``2``,
    numLib.num_CONV ``3``, numLib.num_CONV ``4``, CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.eqRecRaTower_data  Model_BasisEq.lean:400 *)
Theorem CL_Model_eqRecRaTower_data:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(psi:CL_Name -> num) (rho:num -> 'V).
       CL_Semantics_WellDenoted L rho (CL_Model_eqRecRaTower psi) /\
       L.Mem (CL_Semantics_interp L rho (CL_Model_eqRecRaTower psi))
         (CL_Semantics_interp L rho (CL_Model_eqRecTy psi)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  let
    val basic = [CL_Semantics_interp_bvar, CL_Semantics_interp_sort,
                 eqRec_cons_indices, CL_Semantics_WellDenoted_def]
    val step = first_assum (fn th => match_mp_tac (MATCH_MP eqRec_lam_pi_step th)) >> conj_tac
    fun enter x = qx_gen_tac x >>
      asm_simp_tac (srw_ss()) [CL_Semantics_interp_bvar, CL_Semantics_interp_sort, eqRec_cons_indices] >>
      disch_tac
    val next = reverse conj_tac >-
      asm_simp_tac bool_ss [CL_Semantics_interp_pi, CL_SetModel_IsTy_piV]
  in
    rewrite_tac [CL_Model_eqRecRaTower_def, CL_Model_eqRecTy_def] >>
    step >- asm_simp_tac (srw_ss()) (basic @ [CL_Model_WellDenotedTy_def, CL_SetTheory_IsTy_univ]) >>
    enter `Aset` >> next >>
    step >- (simp (basic @ [CL_Model_WellDenotedTy_def]) >>
             metis_tac [CL_SetTheory_IsTy_of_mem_univ]) >>
    enter `a` >> next >>
    drule_then (qspecl_then [`psi`, `Aset`, `a`, `rho`] mp_tac)
      CL_Model_eqRecMotiveTy_data >>
    impl_tac >- asm_simp_tac bool_ss [] >> strip_tac >>
    step >- first_assum ACCEPT_TAC >>
    enter `M` >> next >>
    drule_then (qspecl_then [`psi`, `Aset`, `a`, `M`, `rho`] mp_tac)
      CL_Model_eqRecMinorTy_data >>
    impl_tac >- asm_simp_tac bool_ss [] >> strip_tac >>
    step >- first_assum ACCEPT_TAC >>
    enter `mn` >> next >>
    step >- (simp (basic @ [CL_Model_WellDenotedTy_def]) >>
             metis_tac [CL_SetTheory_IsTy_of_mem_univ]) >>
    enter `bb` >> next >>
    drule_then (qspecl_then [`psi`, `4`, `3`, `0`,
      `CL_Semantics_cons bb (CL_Semantics_cons mn (CL_Semantics_cons M
         (CL_Semantics_cons a (CL_Semantics_cons Aset rho))))`, `Aset`, `a`, `bb`] mp_tac)
      CL_Model_eqSpine_interp >>
    asm_simp_tac (srw_ss()) [eqRec_cons_indices] >> strip_tac >>
    step >- asm_simp_tac bool_ss [CL_Model_WellDenotedTy_def, CL_SetTheory_IsTy_eqv] >>
    (* The major proof identifies bb with a and h with pt. *)
    enter `h` >>
    asm_simp_tac (srw_ss()) (CL_Semantics_interp_app :: basic) >>
    `L.Mem (CL_SetTheory_app L M bb) (CL_SetModel_piV L (CL_SetTheory_eqv L a bb)
      (\_. CL_SetTheory_univ L (psi CL_u1N)))` by
      (drule_then (qspecl_then [`Aset`, `M`, `bb`,
         `\x. CL_SetModel_piV L (CL_SetTheory_eqv L a x)
              (\_. CL_SetTheory_univ L (psi CL_u1N))`] mp_tac) CL_SetModel_app_mem_piV >>
       asm_simp_tac (srw_ss()) [GSYM CL_Model_eqRecMotiveSpace_def]) >>
    `L.Mem (CL_SetTheory_app L (CL_SetTheory_app L M bb) h)
       (CL_SetTheory_univ L (psi CL_u1N))` by
      (drule_then (qspecl_then [`CL_SetTheory_eqv L a bb`, `CL_SetTheory_app L M bb`, `h`,
        `\_. CL_SetTheory_univ L (psi CL_u1N)`] mp_tac) CL_SetModel_app_mem_piV >>
       fs []) >>
    drule_then (qspecl_then [`a`, `bb`, `h`] mp_tac) CL_Model_eqRec_major_collapse >>
    impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
    conj_tac >- metis_tac [] >> metis_tac [CL_SetTheory_IsTy_of_mem_univ]
  end
QED
