Theory CL3_Verify_Cached_BridgeC_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Basis CLT3_Kernel_Error CLT_Kernel_Env CLT3_Cached_IotaReadC CLT3_Cached_CheckerC
  CLT3_Kernel_NatOpPinSet CLT3_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_FEnv
  CLT3_Cached_StateC CLT3_Cached_ParsedC CLT_Verify_EnvWF CL3_Kernel_CheckDecl_1 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3
  CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7
  CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11
  CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15
  CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19
  CL3_Verify_Cached_BridgeCS4_1 CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2
  CL3_Verify_Cached_GenRecC_3 CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5
  CL3_Verify_Cached_GenRecC_6 CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8
  CL3_Verify_Cached_GenRecC_9 CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11
  CL3_Verify_Cached_GenRecC_12 CL3_Verify_Cached_GenRecC_13 CL3_Verify_Cached_GenRecC_14
  CL3_Verify_Cached_GenRecC_15 CL3_Verify_Cached_GenRecC_16 CL3_Verify_Cached_GenRecC_17
  CL3_Verify_Cached_GenRecC_18 CL3_Verify_Cached_GenRecC_19 CL3_Verify_Cached_GenRecC_20
  CL3_Verify_Cached_GenRecC_21 CL3_Verify_Cached_GenRecC_22 CL3_Verify_Cached_GenRecC_23
  CL3_Verify_Cached_GenRecC_24 CL3_Verify_Cached_GenRecC_25 CL3_Verify_Cached_GenRecC_26
  CL3_Verify_Cached_GenRecC_27 CL3_Verify_Cached_GenRecC_28 CL3_Verify_Cached_GenRecC_29
  CL3_Verify_Cached_GenRecC_30 CL3_Verify_Cached_GenRecC_31 CL3_Verify_Cached_GenRecC_32
  CL3_Verify_Cached_GenRecC_33 CL3_Verify_Cached_GenRecC_34 CL3_Verify_Cached_GenRecC_35
  CL3_Verify_Cached_GenRecC_36 CL3_Verify_Cached_GenRecC_37 CL3_Kernel_CheckerBase_1 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_BridgeC_1
  CL3_Verify_Cached_BridgeC_2 CL3_Verify_Cached_BridgeC_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem checkDeclKindC_nonind_run[local]:
  CL_EnvWF env /\ CL_Cached_CSOK CL_CheckMode_verified F env s0 /\
  (!block nP. pd <> CL_Declaration_indDecl block nP) /\
  CL_Cached_checkDeclKindC CL_CheckMode_verified pins (CL_mkFEnv env) pd s0 =
    CL_Except_ok (fe, st) ==>
  CL_Cached_CSOKF st /\ fe = CL_mkFEnv fe.env /\
  (?FF. CL_checkDeclKind_CheckM (CL_fueledOps CL_CheckMode_verified FF) pins env pd =
        CL_Except_ok fe.env)
Proof
  strip_tac >>
  drule_all CL_Cached_checkDeclKindC_spec >>
  simp [CL_Triple_CheckCM_run, CL_Cached_Runs_def, CL_checkDeclKind_datF] >>
  strip_tac >> first_x_assum (drule_then strip_assume_tac) >>
  metis_tac [CL_Cached_CSOK_residue]
QED

(* Lean: ConLeche.Cached.checkDeclStepC_run  Verify_Cached_BridgeC.lean:280 *)
Theorem CL_Cached_checkDeclStepC_run:
  !(pins:CL_NatOpPinSet list) (env:CL_Env).
    CL_EnvWF env ==>
    (!(pd:CL_Declaration) (s0:CL_Cached_CState).
       CL_Cached_CSOKF s0 ==>
       (!(fe':CL_FEnv).
          CL_FEnv_ok fe' ==>
          (!(s':CL_Cached_CState).
             CL_Cached_checkDeclStepC CL_CheckMode_verified pins (CL_mkFEnv env) pd s0 =
               CL_Except_ok (fe', s') ==>
             CL_Cached_CSOKF s' /\
             fe' = CL_mkFEnv fe'.env /\
             (?(FF:num).
                CL_checkDecl_CheckM CL_CheckMode_verified (CL_fueledOps CL_CheckMode_verified FF) pins env
                  pd =
                  CL_Except_ok fe'.env))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Cached_checkDeclStepC _ _ _ _ _ = _` mp_tac >>
  simp [CL_Cached_checkDeclStepC_def, CL_StateT_bind_ok, CL_Cached_flushC_run,
        CL_Cached_checkDeclC_def] >>
  Cases_on `CL_basisNamesOk pd` >>
  simp [LET_THM, CL_StateT_bind_ok, CL_StateT_pure_apply, CL_StateT_throw_apply] >>
  strip_tac >> gvs [] >>
  sg `CL_Cached_CSOKF s' /\ fe' = CL_mkFEnv fe'.env /\
      (?FF. CL_checkDeclKind_CheckM (CL_fueledOps CL_CheckMode_verified FF) pins env pd =
            CL_Except_ok fe'.env)`
  >- (Cases_on `?block nP. pd = CL_Declaration_indDecl block nP`
      >- (gvs [CL_Cached_checkDeclKindC_def, CL_Cached_checkIndDeclC_def] >>
          qpat_x_assum `(if _ then _ else _) _ = _` mp_tac >>
          IF_CASES_TAC >> simp [CL_StateT_throw_apply] >> strip_tac >>
          metis_tac [CL_Cached_checkModeledOrNativeSF_run, CL_Cached_CSOKF_flushed]) >>
      match_mp_tac (GEN_ALL checkDeclKindC_nonind_run) >>
      qexists_tac `CL_Cached_CState_flushed s0` >>
      fs [CL_Cached_flushC_csok]) >>
  metis_tac [CL_checkDecl_of_kind]
QED
