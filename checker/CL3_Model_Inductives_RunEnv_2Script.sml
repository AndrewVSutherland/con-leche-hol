Theory CL3_Model_Inductives_RunEnv_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Verify_EnvPreds CLT_Kernel_ExprOps
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CLT3_Kernel_CoreDefs CL3_Verify_EnvGuards_1
  CL3_Verify_EnvExt_Reads_1 CL3_Verify_EnvExt_Reads_2 CL3_Verify_EnvExt_Reads_3 CL3_Verify_EnvExt_Reads_4
  CL3_Verify_EnvExt_Reads_5 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Kernel_CoreDefs_1 CL3_Model_Inductives_RunEnv_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.EnvModelM.storedFacts  Model_Inductives_RunEnv.lean:96 *)
Theorem CL_Model_EnvModelM_storedFacts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Model_NatFacts env ==>
       CL_Verify_StoredFacts env)
Proof
  rpt strip_tac >>
  `CL_Model_NatOpGuardLaw env` by
    (drule CL_Model_natOpGuardLaw_of >>
     disch_then (qspecl_then [`env`, `mp`] mp_tac) >> simp []) >>
  fs [CL_Model_EnvModel_def, CL_Model_NatFacts_def, CL_Verify_StoredFacts_def] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (fs [CL_ProjOkT_def] >> rpt strip_tac >>
      res_tac >> fs [CL_TableHead_def]) >>
  `!c. MEM c CL_natOpNames /\ (c = CL_natBeqName \/ c = CL_natBleName) /\
       IS_SOME (CL_Env_findQ env c) ==>
       IS_SOME (CL_Env_findQ env CL_boolTrueName) /\
       IS_SOME (CL_Env_findQ env CL_boolFalseName)` by
    (gen_tac >> disch_tac >>
     `CL_natOpGuard env c` by metis_tac [CL_Model_NatOpGuardLaw_def] >>
     drule CL_natOpGuard_inv >> metis_tac [IS_SOME_EXISTS]) >>
  `MEM CL_natBeqName CL_natOpNames /\ MEM CL_natBleName CL_natOpNames` by
    simp [CL_natOpNames_def] >>
  metis_tac []
QED
