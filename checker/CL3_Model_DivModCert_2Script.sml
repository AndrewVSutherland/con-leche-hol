Theory CL3_Model_DivModCert_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Currency
  CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_WellDenoted CLT_SetModel_Ops
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_TypeU
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Level CLT_Verify_Shift CLT3_Kernel_Checker
  CLT3_Kernel_Env CLT3_Kernel_NatOpPinSet CLT_SetTheory_Derive_Univ CLT_Verify_InferLeaves CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Verify_EnvWF_1 CL_Verify_Denote_1
  CL_Kernel_ExprOps_1 CL3_Semantics_DivModEval_1 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
  CL3_Verify_Denote_Pinned_1 CL3_Kernel_Checker_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_TypeChecker_1
  CL3_Model_Claims_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Env_Laws_1 CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3
  CL3_Verify_DivModInv_1 CL3_Verify_EnvGuards_1 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3
  CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8
  CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Model_DivModCert_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem dm_stored_type_facts[local]:
  CL_Model_EnvModelM L env m blocks /\
  CL_Env_findQ env n = SOME ci /\
  CL_Verify_denote m env psi 0 (CL_ConstantInfo_toConstantVal ci).type = SOME ta ==>
  L.Mem (CL_Semantics_interp L rho (m n psi)) (CL_Semantics_interp L rho ta) /\
  CL_Semantics_WellDenoted L rho ta
Proof
  strip_tac >>
  drule CL_Env_findQ_mem >> strip_tac >>
  drule CL_Env_findQ_name >> strip_tac >>
  qpat_x_assum `CL_Model_EnvModelM _ _ _ _`
    (fn th =>
      let val fields = CONJUNCT2 (REWRITE_RULE [CL_Model_EnvModelM_def] th)
      in map_every assume_tac [CONJUNCT1 fields, CONJUNCT1 (CONJUNCT2 fields)] end) >>
  metis_tac [CL_Model_WellDenotedTy_def]
QED

(* Lean: ConLeche.Model.dmBinV_of_stored  Model_DivModCert.lean:184 *)
Theorem CL_Model_dmBinV_of_stored:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(psi:CL_Name -> num) (oo:CL_Name) (cio:CL_ConstantInfo).
          CL_Env_findQ env oo = SOME cio ==>
          (!(codN:CL_Name).
             (CL_ConstantInfo_toConstantVal cio).type =
               CL_Expr_forallE (CL_Expr_const CL_natName [])
                 (CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_const codN [])) ==>
             (!(ciN:CL_ConstantInfo) (codCi:CL_ConstantInfo).
                CL_Env_findQ env CL_natName = SOME ciN ==>
                (CL_ConstantInfo_toConstantVal ciN).levelParams = [] ==>
                CL_Env_findQ env codN = SOME codCi ==>
                (CL_ConstantInfo_toConstantVal codCi).levelParams = [] ==>
                (!(rho:num -> 'V).
                   CL_Model_DmBinV L (CL_Semantics_interp L rho (FST mp CL_natName psi))
                     (CL_Semantics_interp L rho (FST mp codN psi))
                     (CL_Semantics_interp L rho (FST mp oo psi)))))))
Proof
  rpt strip_tac >>
  `CL_Verify_denote (FST mp) env psi 0 (CL_ConstantInfo_toConstantVal cio).type =
     SOME (CL_Term_Term_pi (FST mp CL_natName psi) (CL_Term_Term_pi (FST mp CL_natName psi) (FST mp codN psi)))`
    by (asm_rewrite_tac [] >> metis_tac [CL_Model_denote_pinnedBinTy]) >>
  `L.Mem (CL_Semantics_interp L rho (FST mp oo psi))
     (CL_Semantics_interp L rho (CL_Term_Term_pi (FST mp CL_natName psi) (CL_Term_Term_pi (FST mp CL_natName psi) (FST mp codN psi)))) /\
   CL_Semantics_WellDenoted L rho (CL_Term_Term_pi (FST mp CL_natName psi) (CL_Term_Term_pi (FST mp CL_natName psi) (FST mp codN psi)))`
    by (irule dm_stored_type_facts >> metis_tac []) >>
  metis_tac [CL_Model_dmBinV_of_parts]
QED

(* Lean: ConLeche.Model.dmUnV_of_stored  Model_DivModCert.lean:213 *)
Theorem CL_Model_dmUnV_of_stored:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(psi:CL_Name -> num) (oo:CL_Name) (cio:CL_ConstantInfo).
          CL_Env_findQ env oo = SOME cio ==>
          (!(codN:CL_Name).
             (CL_ConstantInfo_toConstantVal cio).type =
               CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_const codN []) ==>
             (!(ciN:CL_ConstantInfo) (codCi:CL_ConstantInfo).
                CL_Env_findQ env CL_natName = SOME ciN ==>
                (CL_ConstantInfo_toConstantVal ciN).levelParams = [] ==>
                CL_Env_findQ env codN = SOME codCi ==>
                (CL_ConstantInfo_toConstantVal codCi).levelParams = [] ==>
                (!(rho:num -> 'V).
                   CL_Model_DmUnV L (CL_Semantics_interp L rho (FST mp CL_natName psi))
                     (CL_Semantics_interp L rho (FST mp codN psi))
                     (CL_Semantics_interp L rho (FST mp oo psi)))))))
Proof
  rpt strip_tac >>
  `CL_Verify_denote (FST mp) env psi 0 (CL_ConstantInfo_toConstantVal cio).type =
     SOME (CL_Term_Term_pi (FST mp CL_natName psi) (FST mp codN psi))`
    by (`CL_Verify_denote (FST mp) env psi 0 (CL_Expr_const CL_natName []) =
          SOME (FST mp CL_natName psi)` by metis_tac [CL_Model_denote_levelless_const] >>
        `CL_Verify_denote (FST mp) env psi 1 (CL_Expr_const codN []) =
          SOME (FST mp codN psi)` by metis_tac [CL_Model_denote_levelless_const] >>
        asm_simp_tac (srw_ss ()) [CL_Verify_denote_forallE, CL_Expr_instantiate1_def]) >>
  `L.Mem (CL_Semantics_interp L rho (FST mp oo psi))
     (CL_Semantics_interp L rho (CL_Term_Term_pi (FST mp CL_natName psi) (FST mp codN psi))) /\
   CL_Semantics_WellDenoted L rho (CL_Term_Term_pi (FST mp CL_natName psi) (FST mp codN psi))`
    by (irule dm_stored_type_facts >> metis_tac []) >>
  metis_tac [CL_Model_dmUnV_of_parts]
QED
