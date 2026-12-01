Theory CL3_Verify_Cached_MainC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_NatOpPinSet CLT3_Kernel_Env CLT3_Kernel_FEnv CLT3_Cached_Justify
  CLT3_Cached_Decls CLT_Kernel_Env CLT_SetTheory_Core CL3_Model_Fold_1 CL3_Model_Fold_2 CL3_Model_Fold_3
  CL3_Model_Fold_4 CL3_Model_Fold_5 CL3_Model_Fold_6 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_DeclsRun_1 CL3_Cached_Decls_1
  CL3_Cached_Decls_2 CL3_Cached_Decls_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.checkDecls_sound  Verify_Cached_MainC.lean:33 *)
Theorem CL_Cached_checkDecls_sound:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(pins:CL_NatOpPinSet list) (maxNatSize:num) (ds:CL_Declaration list) (env':CL_Env).
       CL_Cached_checkDecls CL_CheckMode_verified pins maxNatSize ds = CL_Except_ok env' ==>
       (?(x:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          (CL_Model_EnvModel L env' (FST x) /\ CL_Model_EnvModelM L env' (FST x) (SND x)) /\ T))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  simp [CL_Cached_checkDecls_def] >> disch_tac >>
  drule CL_Cached_checkDecls_run >>
  simp [CL_Cached_solutionOf_def] >>
  disch_then (qx_choosel_then [`n`, `fe`] strip_assume_tac) >>
  `(CL_mkFEnv CL_Env_empty).env = CL_Env_empty` by
    simp [CL_mkFEnv_def, CL_FEnv_ofParts_def] >>
  `CL_Model_EnvModelOk L CL_Env_empty` by
    (drule_then ACCEPT_TAC CL_Model_EnvModelOk_empty) >>
  `CL_Model_EnvModelOk L fe.env` by
    (drule_then (qspecl_then
       [`pins`, `maxNatSize`, `CL_Cached_sideRecords NONE ds`,
        `(0, CL_mkFEnv CL_Env_empty)`, `(n, fe)`] mp_tac)
       CL_Cached_declsRun_model >>
     asm_rewrite_tac [pairTheory.SND]) >>
  qpat_x_assum `fe.env = env'` (SUBST_ALL_TAC o SYM) >>
  drule_then (qspec_then `fe.env` mp_tac) CL_Model_EnvModelOk_nonempty >>
  asm_rewrite_tac [] >> simp []
QED
