Theory CL3_Model_NatEqs_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_EnvWF_1 CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_Kernel_Basis_Names CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote
  CLT_SetTheory_Derive_TypeU CLT_Model_Currency CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem stored_head_semantics[local]:
  CL_Model_EnvModelM L env m blocks /\
  CL_Env_findQ env n = SOME ci /\
  CL_Verify_denote m env psi 0 (CL_ConstantInfo_toConstantVal ci).type = SOME ty ==>
  (!rho. L.Mem (CL_Semantics_interp L rho (m n psi))
               (CL_Semantics_interp L rho ty)) /\
  (!rho. CL_Semantics_WellDenoted L rho ty)
Proof
  strip_tac >>
  imp_res_tac CL_Env_findQ_mem >> imp_res_tac CL_Env_findQ_name >>
  qpat_x_assum `CL_Model_EnvModelM _ _ _ _` mp_tac >>
  simp [CL_Model_EnvModelM_def, CL_Model_WellDenotedTy_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.natBinHead_of_stored  Model_NatEqs.lean:509 *)
Theorem CL_Model_natBinHead_of_stored:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(psi:CL_Name -> num) (oo:CL_Name) (cio:CL_ConstantInfo).
          CL_Env_findQ env oo = SOME cio ==>
          (CL_ConstantInfo_toConstantVal cio).levelParams = [] ==>
          (!(codN:CL_Name).
             (CL_ConstantInfo_toConstantVal cio).type =
               CL_Expr_forallE (CL_Expr_const CL_natName [])
                 (CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_const codN [])) ==>
             (!(ciN:CL_ConstantInfo) (codCi:CL_ConstantInfo).
                CL_Env_findQ env CL_natName = SOME ciN ==>
                (CL_ConstantInfo_toConstantVal ciN).levelParams = [] ==>
                CL_Env_findQ env codN = SOME codCi ==>
                (CL_ConstantInfo_toConstantVal codCi).levelParams = [] ==>
                CL_Model_NatBinHead L env (FST mp) psi (CL_Expr_const oo [])
                  (\(rho:num -> 'V). CL_Semantics_interp L rho (FST mp codN psi))))))
Proof
  rpt strip_tac >>
  `CL_Verify_denote (FST mp) env psi 0 (CL_ConstantInfo_toConstantVal cio).type =
     SOME (CL_Term_Term_pi (FST mp CL_natName psi) (CL_Term_Term_pi (FST mp CL_natName psi) (FST mp codN psi)))` by
    (asm_rewrite_tac [] >> metis_tac [CL_Model_denote_pinnedBinTy]) >>
  drule_all stored_head_semantics >> strip_tac >>
  irule CL_Model_natBinHead_of_parts >>
  `CL_Verify_denote (FST mp) env psi 2 (CL_Expr_const oo []) =
     SOME (FST mp oo psi)` by metis_tac [CL_Model_denote_levelless_const] >>
  fs [CL_Model_EnvModel_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.natUnHead_of_stored  Model_NatEqs.lean:538 *)
Theorem CL_Model_natUnHead_of_stored:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(psi:CL_Name -> num) (oo:CL_Name) (cio:CL_ConstantInfo).
          CL_Env_findQ env oo = SOME cio ==>
          (CL_ConstantInfo_toConstantVal cio).levelParams = [] ==>
          (CL_ConstantInfo_toConstantVal cio).type =
            CL_Expr_forallE (CL_Expr_const CL_natName []) (CL_Expr_const CL_natName []) ==>
          (!(ciN:CL_ConstantInfo).
             CL_Env_findQ env CL_natName = SOME ciN ==>
             (CL_ConstantInfo_toConstantVal ciN).levelParams = [] ==>
             CL_Model_NatUnHead L env (FST mp) psi (CL_Expr_const oo [])
               (\(rho:num -> 'V). CL_Semantics_interp L rho (FST mp CL_natName psi)))))
Proof
  rpt strip_tac >>
  `CL_Verify_denote (FST mp) env psi 0 (CL_ConstantInfo_toConstantVal cio).type =
     SOME (CL_Term_Term_pi (FST mp CL_natName psi) (FST mp CL_natName psi))` by
    (asm_rewrite_tac [] >> metis_tac [CL_Model_denote_pinnedUnTy]) >>
  drule_all stored_head_semantics >> strip_tac >>
  irule CL_Model_natUnHead_of_parts >>
  `CL_Verify_denote (FST mp) env psi 2 (CL_Expr_const oo []) =
     SOME (FST mp oo psi)` by metis_tac [CL_Model_denote_levelless_const] >>
  fs [CL_Model_EnvModel_def] >>
  metis_tac []
QED
