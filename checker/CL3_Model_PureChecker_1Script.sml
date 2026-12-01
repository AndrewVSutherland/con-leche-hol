Theory CL3_Model_PureChecker_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_Error CLT3_Kernel_NatOpPinSet CLT3_IsModel CLT_Kernel_Name CLT3_Kernel_Env CLT3_Cached_Decls
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CL3_Verify_IsModelRecords_1 CL3_Verify_IsModelRecords_2
  CL3_Verify_IsModelRecords_3 CL3_Model_Denotes_1 CL3_Model_Denotes_2 CL3_Model_IsModelBridge_1
  CL3_Model_IsModelBridge_2 CL3_Model_IsModelBridge_3 CL3_Model_IsModelBridge_4 CL3_Model_IsModelBridge_5
  CL3_Model_IsModelBridge_6 CL3_Model_IsModelBridge_7 CL3_Model_IsModelBridge_8 CL3_Model_IsModelBridge_9
  CL3_Model_IsModelBridge_10 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Verify_Cached_MainC_1 CLT3_Cached_Justify
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.model_exists  Model_PureChecker.lean:30 *)
Theorem CL_model_exists:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(pins:CL_NatOpPinSet list) (maxNatSize:num) (ds:CL_Declaration list).
       CL_Except_isOk (CL_Cached_checkDecls CL_CheckMode_verified pins maxNatSize ds) ==>
       (?(model:CL_Name -> num list -> 'V).
          CL_IsModel L model (\(x:CL_ConstantInfo). MEM x (CL_constantsOf ds))))
Proof
  rpt gen_tac >> strip_tac >>
  rpt gen_tac >> simp [CL_Except_isOk_eq] >> strip_tac >>
  ‘CL_RecordsStored (\x. MEM x (CL_constantsOf ds)) a’ by
    (mp_tac (Q.SPECL [‘CL_CheckMode_verified’, ‘pins’, ‘maxNatSize’, ‘ds’, ‘NONE’, ‘a’]
       CL_Cached_checkDecls_recordsStored) >>
     fs [CL_Cached_checkDecls_def, CL_Cached_sideRecords_def]) >>
  drule CL_Cached_checkDecls_sound >>
  disch_then (qspecl_then [‘pins’, ‘maxNatSize’, ‘ds’, ‘a’] mp_tac) >>
  impl_tac >- simp [] >>
  strip_tac >>
  qexists_tac ‘CL_posModel L (CL_Model_cvalOf L (FST x)) a’ >>
  irule CL_isModel_of_envModelM >>
  simp []
QED
