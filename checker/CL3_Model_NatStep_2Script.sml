Theory CL3_Model_NatStep_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_Kernel_CoreDefs CLT_Semantics_WellDenoted CL_Verify_EnvGuards_1 CL_Verify_Denote_Lemmas_1
  CLT_Model_Rules_Inputs CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote CL3_Model_NatSem_1
  CL3_Model_NatSem_2 CL3_Model_NatSem_3 CL3_Model_NatSem_4 CL3_Model_NatSem_5 CL3_Model_NatSem_6
  CL3_Model_NatSem_7 CL3_Model_NatSem_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_NatStep_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.natSuccRow_of  Model_NatStep.lean:83 *)
Theorem CL_Model_natSuccRow_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(phi:CL_Name -> num). CL_Model_Rules_NatSuccRow L env (FST mp) phi))
Proof
  rw [CL_Model_Rules_NatSuccRow_def] >>
  drule CL_natLitSupported_inv >> strip_tac >>
  drule CL_Verify_denote_app_inv >> strip_tac >>
  ‘(CL_ConstantInfo_toConstantVal (CL_ConstantInfo_ctorInfo cv1 i1 j1 T1)).levelParams = []’
    by simp [CL_ConstantInfo_toConstantVal_def] >>
  ‘fa = FST mp CL_natSuccName phi’ by metis_tac [CL_Model_denote_head] >>
  ‘aa = CL_Model_natLit L env (FST mp) phi n’
    by metis_tac [CL_Model_denote_rawNatLit, SOME_11] >>
  qexists_tac ‘CL_Model_natLit L env (FST mp) phi (n + 1)’ >>
  conj_tac >- metis_tac [CL_Model_denote_natLit_spine] >>
  ‘CL_Model_natLit L env (FST mp) phi (n + 1) =
     CL_Term_Term_app (FST mp CL_natSuccName phi) (CL_Model_natLit L env (FST mp) phi n)’
    by metis_tac [CL_Model_natLit_succ] >>
  simp []
QED
