Theory CL3_Model_NatEqs_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_EnvWF_1 CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_Semantics_WellDenoted CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Kernel_CoreDefs
  CLT_Verify_Denote CLT_Verify_Level CLT_Model_Currency CLT_SetTheory_Derive_TypeU CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3
  CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem natBool_denote_levelless[local]:
  !env acval psi d n ci.
    CL_Env_findQ env n = SOME ci ==>
    (CL_ConstantInfo_toConstantVal ci).levelParams = [] ==>
    CL_Verify_denote acval env psi d (CL_Expr_const n []) = SOME (acval n psi)
Proof
  rw [CL_Verify_denote_def] >>
  AP_TERM_TAC >> simp [CL_Level_substFn_def, FUN_EQ_THM]
QED

(* Lean: ConLeche.Model.natBoolConst_package  Model_NatEqs.lean:747 *)
Theorem CL_Model_natBoolConst_package:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(psi:CL_Name -> num) (n:CL_Name) (ci:CL_ConstantInfo).
          CL_Env_findQ env n = SOME ci ==>
          (CL_ConstantInfo_toConstantVal ci).levelParams = [] ==>
          (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_const CL_boolName [] ==>
          (!(ciB:CL_ConstantInfo).
             CL_Env_findQ env CL_boolName = SOME ciB ==>
             (CL_ConstantInfo_toConstantVal ciB).levelParams = [] ==>
             (?(ea:CL_Term_Term).
                CL_Verify_denote (FST mp) env psi 2 (CL_Expr_const n []) = SOME ea /\
                (!(rho:num -> 'V).
                   CL_Semantics_Sat L (CL_Model_natCtx2 L env (FST mp) psi) rho ==>
                   CL_Semantics_WellDenoted L rho ea /\
                   L.Mem (CL_Semantics_interp L rho ea) (CL_Semantics_interp L rho (FST mp CL_boolName psi)))))))
Proof
  rpt strip_tac >>
  `CL_Verify_denote (FST mp) env psi 0 (CL_Expr_const CL_boolName []) =
     SOME (FST mp CL_boolName psi)` by metis_tac [natBool_denote_levelless] >>
  `MEM ci env.consts` by metis_tac [CL_Env_findQ_mem] >>
  `CL_ConstantInfo_name ci = n` by metis_tac [CL_Env_findQ_name] >>
  qexists_tac `FST mp n psi` >> conj_tac
  >- metis_tac [natBool_denote_levelless] >>
  rpt strip_tac
  >- (fs [CL_Model_EnvModel_def] >> metis_tac []) >>
  fs [CL_Model_EnvModelM_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.natBool_isTy  Model_NatEqs.lean:771 *)
Theorem CL_Model_natBool_isTy:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(psi:CL_Name -> num) (n:CL_Name) (ci:CL_ConstantInfo).
          CL_Env_findQ env n = SOME ci ==>
          (CL_ConstantInfo_toConstantVal ci).type = CL_Expr_const CL_boolName [] ==>
          (!(ciB:CL_ConstantInfo).
             CL_Env_findQ env CL_boolName = SOME ciB ==>
             (CL_ConstantInfo_toConstantVal ciB).levelParams = [] ==>
             (!(rho:num -> 'V). CL_SetTheory_IsTy L (CL_Semantics_interp L rho (FST mp CL_boolName psi))))))
Proof
  rpt strip_tac >>
  `CL_Verify_denote (FST mp) env psi 0 (CL_Expr_const CL_boolName []) =
     SOME (FST mp CL_boolName psi)` by metis_tac [natBool_denote_levelless] >>
  `MEM ci env.consts` by metis_tac [CL_Env_findQ_mem] >>
  fs [CL_Model_EnvModelM_def] >> metis_tac [CL_Model_WellDenotedTy_def]
QED
