Theory CL3_Model_IsModelBridge_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Name CLT_Semantics_Interp CLT3_IsModel CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_SetTheory_Derive_Empty CL3_Model_Denotes_1 CL3_Model_Denotes_2 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_IsModelBridge_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.cvalLocal_ofEnvModelM  Model_IsModelBridge.lean:154 *)
Theorem CL_cvalLocal_ofEnvModelM:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST m) /\ CL_Model_EnvModelM L env (FST m) (SND m) ==>
       CL_CvalLocal (CL_Model_cvalOf L (FST m)) env)
Proof
  rw [CL_CvalLocal_def, CL_Model_cvalOf_def, CL_Model_EnvModel_def] >>
  metis_tac []
QED
