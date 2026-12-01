Theory CL3_Model_DeclsRun_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_NatOpPinSet CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Kernel_Env
  CLT3_Cached_ParsedC CLT_SetTheory_Core CLT_Verify_EnvWF CLT3_Cached_StateC CLT_Kernel_Expr
  CLT3_Cached_Justify CLT3_Kernel_Expr CLT3_Cached_Decls CL3_Kernel_CheckDecl_1 CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Semantics_Bridge_Sound_1 CL3_Model_Fold_1 CL3_Model_Fold_2 CL3_Model_Fold_3
  CL3_Model_Fold_4 CL3_Model_Fold_5 CL3_Model_Fold_6 CL3_Verify_Cached_BridgeC_1 CL3_Verify_Cached_BridgeC_2
  CL3_Verify_Cached_BridgeC_3 CL3_Verify_Cached_BridgeC_4 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_RunEnv_1
  CL3_Model_Inductives_RunEnv_2 CL3_Model_Inductives_RunEnv_3 CL3_Kernel_CheckerBase_1 CL3_Model_Cover_1
  CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Semantics_EnvFacts_1
  CL3_Cached_Decls_1 CL3_Cached_Decls_2 CL3_Cached_Decls_3 CLT_Model_Env_EnvModel
  CL3_Verify_Cached_DeclPushes_1 CL3_Verify_Cached_DeclPushes_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.checkDeclStepC_model  Model_DeclsRun.lean:31 *)
Theorem CL_Cached_checkDeclStepC_model:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(pins:CL_NatOpPinSet list) (fe:CL_FEnv).
       CL_FEnv_ok fe ==>
       (!(fe1:CL_FEnv).
          CL_FEnv_ok fe1 ==>
          (!(pd:CL_Declaration) (s:CL_Cached_CState) (s1:CL_Cached_CState).
             fe = CL_mkFEnv fe.env ==>
             CL_Model_EnvModelOk L fe.env ==>
             CL_Cached_CSOKF s ==>
             CL_Cached_checkDeclStepC CL_CheckMode_verified pins fe pd s = CL_Except_ok (fe1, s1) ==>
             CL_Model_EnvModelOk L fe1.env /\
             fe1 = CL_mkFEnv fe1.env /\
             CL_Cached_CSOKF s1 /\
             (?(FF:num).
                CL_checkDecl_CheckM CL_CheckMode_verified (CL_fueledOps CL_CheckMode_verified FF) pins
                  fe.env
                  pd =
                  CL_Except_ok fe1.env))))
Proof
  rpt strip_tac
  >> qpat_x_assum `CL_Model_EnvModelOk L fe.env` (strip_assume_tac o REWRITE_RULE [CL_Model_EnvModelOk_def])
  >> `CL_EnvWF fe.env` by fs [CL_Model_EnvModel_def]
  >> `CL_Cached_checkDeclStepC CL_CheckMode_verified pins (CL_mkFEnv fe.env) pd s = CL_Except_ok (fe1,s1)` by metis_tac []
  >> drule_all CL_Cached_checkDeclStepC_run
  >> strip_tac
  >> rpt conj_tac
  >> TRY (first_assum ACCEPT_TAC)
  >> metis_tac [CL_Model_declStep_preserves, CL_Semantics_checkDeclRun_ofEnvFactsK]
QED

Theorem checkDeclStepC_preserves_FEnv_ok[local]:
  CL_Cached_checkDeclStepC mode pins fe pd s = CL_Except_ok (fe',s') ==>
  CL_FEnv_ok fe ==> CL_FEnv_ok fe'
Proof
  rpt strip_tac >>
  drule (SIMP_RULE (srw_ss()) [CL_Cached_Yields_def] checkDeclStepC_pushes_any) >>
  disch_then SUBST1_TAC >>
  match_mp_tac CL_FEnv_ok_pushDelta >> first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.Cached.declsRun_model  Model_DeclsRun.lean:45 *)
Theorem CL_Cached_declsRun_model:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(pins:CL_NatOpPinSet list) (maxNatSize:num) (ds:CL_Declaration list) (p:num # CL_FEnv) (q:num # CL_FEnv).
       CL_Cached_DeclsRun CL_CheckMode_verified pins maxNatSize NONE ds p q ==>
       SND p = CL_mkFEnv (SND p).env ==>
       CL_Model_EnvModelOk L (SND p).env ==>
       CL_Model_EnvModelOk L (SND q).env)
Proof
  gen_tac >> disch_tac >> ntac 2 gen_tac >>
  ho_match_mp_tac (Q.SPECL [`CL_CheckMode_verified`, `pins`, `maxNatSize`, `NONE`]
    CL_Cached_DeclsRun_ind) >> simp [] >> rpt strip_tac >>
  `CL_FEnv_ok (SND p)` by metis_tac [CL_FEnv_ok_mkFEnv] >>
  drule CL_Cached_declStep_ok >> simp [CL_Cached_checkRecordC_def] >>
  strip_tac >>
  qpat_x_assum `_ = (_, _)` SUBST_ALL_TAC >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [SND]) >>
  drule_all_then assume_tac checkDeclStepC_preserves_FEnv_ok >>
  assume_tac (Q.SPEC `maxNatSize` CL_Cached_CSOKF_fresh) >>
  drule_all CL_Cached_checkDeclStepC_model >> strip_tac >> metis_tac []
QED
