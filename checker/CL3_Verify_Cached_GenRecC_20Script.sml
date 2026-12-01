Theory CL3_Verify_Cached_GenRecC_20
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Kernel_Env CLT3_Kernel_CheckerBase
  CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Cached_StateC CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4
  CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8
  CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12
  CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16
  CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Verify_Cached_BlockRunC_1
  CL3_Verify_Cached_BlockRunC_2 CL3_Verify_Cached_BlockRunC_3 CL3_Verify_Cached_BlockRunC_4
  CL3_Verify_Cached_BlockRunC_5 CL3_Cached_CheckerC_1 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2
  CL3_Verify_Cached_GenRecC_3 CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5
  CL3_Verify_Cached_GenRecC_6 CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8
  CL3_Verify_Cached_GenRecC_9 CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11
  CL3_Verify_Cached_GenRecC_12 CL3_Verify_Cached_GenRecC_13 CL3_Verify_Cached_GenRecC_14
  CL3_Verify_Cached_GenRecC_15 CL3_Verify_Cached_GenRecC_16 CL3_Verify_Cached_GenRecC_17
  CL3_Verify_Cached_GenRecC_18 CL3_Verify_Cached_GenRecC_19 CL3_Verify_CheckerF_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.ruleR_infer_spec  Verify_Cached_GenRecC.lean:641 *)
Theorem CL_Cached_ruleR_infer_spec:
  !(envR:CL_Env).
    CL_EnvWF envR ==>
    (!(d:num) (e:CL_Expr).
       CL_Expr_WScoped d e ==>
       (!(s0:CL_Cached_CState).
          CL_Cached_CSOKAll CL_CheckMode_verified s0 ==>
          CL_Triple_CheckCM
            ((CL_Cached_sharedOpsRuleR CL_CheckMode_verified (CL_mkFEnv envR)).inferType (CL_mkFEnv envR).env
               d
               e)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:CL_Expr) (s':CL_Cached_CState).
               CL_Cached_CSOKAll CL_CheckMode_verified s' /\
               CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).inferType (CL_mkFEnv envR).env d e) v)))
Proof
  rw [CL_Triple_CheckCM_run, CL_mkFEnv_env, CL_Cached_CSOKAll_def,
      CL_Cached_Runs_def] >>
  drule CL_Cached_ruleR_infer_simG >>
  disch_then (qspecl_then [`envR`, `d`, `e`] mp_tac) >>
  simp [CL_Cached_SimG_def, CL_Cached_RelEC_def, CL_Cached_RelC_def] >>
  metis_tac [CL_Cached_ruleR_infer_simG, CL_Cached_SimG_def]
QED
