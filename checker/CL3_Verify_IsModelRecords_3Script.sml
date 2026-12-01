Theory CL3_Verify_IsModelRecords_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_NatOpPinSet CLT3_IsModel CLT3_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT3_Cached_Justify
  CLT3_Kernel_FEnv CLT3_Kernel_Basis CLT3_Kernel_Error CLT3_Cached_Decls CL3_Verify_Cached_PushChain_1
  CL3_Verify_Cached_PushChain_2 CL3_Verify_Cached_PushChain_3 CL3_Verify_Cached_PushChain_4
  CL3_Verify_Cached_PushChain_5 CL3_Verify_Cached_PushChain_6 CL3_Verify_Driver_Reach_1
  CL3_Verify_Inductives_IotaRead_1 CL3_Verify_Inductives_IotaRead_2 CL3_Verify_Inductives_IotaRead_3
  CL3_Verify_EnvBound_1 CL3_Verify_Driver_Copies_1 CL3_Kernel_Install_1 CL3_Verify_Cached_DeclPushes_1
  CL3_Verify_Cached_DeclPushes_2 CL3_Verify_Cached_DeclPushes_3 CL3_Verify_Cached_DeclPushes_4
  CL3_Verify_Cached_DeclPushes_5 CL3_Cached_Decls_1 CL3_Cached_Decls_2 CL3_Cached_Decls_3
  CL3_Verify_IsModelRecords_1 CL3_Verify_IsModelRecords_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.declsRun_recordsStored  Verify_IsModelRecords.lean:581 *)
Theorem CL_Cached_declsRun_recordsStored:
  !(mode:CL_CheckMode) (pins:CL_NatOpPinSet list) (maxNatSize:num) (J:CL_Cached_Solution option) (ds:CL_Declaration list) (n:num) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    CL_Cached_DeclsRun mode pins maxNatSize J ds (0, CL_mkFEnv CL_Env_empty) (n, fe) ==>
    CL_RecordsStored (\(x:CL_ConstantInfo). MEM x (CL_constantsOf ds)) fe.env
Proof
  rpt gen_tac >> strip_tac >> disch_tac >>
  drule CL_Cached_declsRun_env >> simp [] >> strip_tac >>
  drule CL_Cached_declsRun_chain >>
  disch_then (qspec_then `CL_Env_empty` mp_tac) >>
  simp [CL_Cached_PushChain_refl] >> strip_tac >>
  `CL_NodupNames CL_Env_empty` by simp [CL_NodupNames_def, CL_Env_empty_def] >>
  `CL_NodupNames fe.env` by fs [CL_Cached_PushChain_def] >>
  drule CL_Cached_declsRun_blockRead >> strip_tac >>
  drule CL_Cached_declsRun_reads >>
  disch_then (qspec_then `CL_Env_empty` mp_tac) >>
  PURE_REWRITE_TAC [SND, CL_Cached_PushChain_refl] >> strip_tac >>
  simp [CL_RecordsStored_def] >> qx_gen_tac `c` >>
  simp [CL_mem_constantsOf] >> disch_then (qx_choose_then `d` strip_assume_tac) >>
  `?ci. MEM ci (CL_declConstants d) /\ CL_StoredAs ci c` by
    metis_tac [CL_records_stored] >>
  `MEM ci fe.env.consts` by
    (qpat_x_assum `fe.env = CL_streamEnv _ _` (fn th => REWRITE_TAC [th]) >>
     simp [CL_Driver_mem_streamEnv_consts] >> metis_tac []) >>
  `CL_ConstantInfo_name c = CL_ConstantInfo_name ci` by
    fs [CL_StoredAs_def, CL_ConstantInfo_name_def] >>
  qexists_tac `ci` >> metis_tac [CL_Driver_findQ_of_nodup]
QED

(* Lean: ConLeche.Cached.checkDecls_recordsStored  Verify_IsModelRecords.lean:602 *)
Theorem CL_Cached_checkDecls_recordsStored:
  !(mode:CL_CheckMode) (pins:CL_NatOpPinSet list) (maxNatSize:num) (ds:CL_Declaration list) (justify:CL_Env option) (env:CL_Env).
    CL_Cached_checkDeclsWith mode pins maxNatSize ds justify = CL_Except_ok env ==>
    CL_RecordsStored (\(x:CL_ConstantInfo). MEM x (CL_constantsOf (CL_Cached_sideRecords justify ds))) env
Proof
  rpt gen_tac >> disch_tac >>
  drule CL_Cached_checkDecls_run >> strip_tac >>
  metis_tac [CL_Cached_declsRun_recordsStored]
QED
