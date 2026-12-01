Theory CL3_Verify_Cached_TargetRecC_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Cached_CheckerC
  CLT_Kernel_ExprOps CLT_Verify_EnvWF CLT3_Cached_StateC CL3_Verify_CheckerF_1 CL3_Verify_CheckerF_2
  CL3_Verify_CheckerF_3 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4
  CL3_Verify_Fueled_5 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3
  CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7
  CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11
  CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15
  CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2
  CL3_Verify_Cached_NestPosC_3 CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5
  CL3_Verify_Cached_NestPosC_6 CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8
  CL3_Verify_Cached_NestPosC_9 CL3_Verify_Cached_NestPosC_10 CL3_Verify_Cached_NestPosC_11
  CL3_Verify_Cached_NestPosC_12 CL3_Verify_Cached_NestPosC_13 CL3_Verify_Cached_NestPosC_14
  CL3_Verify_Cached_NestPosC_15 CL3_Verify_Cached_NestPosC_16 CL3_Verify_Cached_NestPosC_17
  CL3_Verify_Cached_NestPosC_18 CL3_Verify_Cached_NestPosC_19 CL3_Verify_Cached_NestPosC_20
  CL3_Verify_Cached_NestPosC_21 CL3_Verify_Cached_NestPosC_22 CL3_Verify_Cached_NestPosC_23
  CL3_Verify_Cached_NestPosC_24 CL3_Verify_Cached_NestPosC_25 CL3_Verify_Cached_NestPosC_26
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_TargetRecC_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.familyTelescopeF_spec  Verify_Cached_TargetRecC.lean:66 *)
Theorem CL_Cached_familyTelescopeF_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(cv:CL_ConstantVal) (caps:CL_IndCaps) (s0:CL_Cached_CState).
       ~CL_Expr_hasFvar cv.type ==>
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_familyTelescope_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
            (CL_mkFEnv env).env
            cv
            caps)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs
              (CL_familyTelescope_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env).env cv caps)
              v /\
            ~CL_Expr_hasFvar v))
Proof
  REWRITE_TAC [CL_mkFEnv_env] >> ACCEPT_TAC CL_Cached_familyTelescopeS_spec
QED
