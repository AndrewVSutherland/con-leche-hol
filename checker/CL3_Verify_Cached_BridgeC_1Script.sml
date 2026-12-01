Theory CL3_Verify_Cached_BridgeC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Cached_CoreC CLT_Kernel_Expr CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Core
  CLT_Kernel_Env CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Cached_StateC
  CLT3_Cached_IndPass CLT3_Kernel_CoreDefs CLT3_Kernel_Level CLT3_Kernel_TrustAxioms CLT3_Kernel_Basis_Names
  CLT3_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Cached_ExprOpsC CLT_Kernel_Level
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4
  CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8
  CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12
  CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16
  CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_SimCS_1 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Kernel_CheckerBase_1 CL3_Kernel_DeclCheck_1
  CL3_Verify_EnvBound_1 CL3_Verify_CheckerF_1 CL3_Verify_CheckerF_2 CL3_Verify_CheckerF_3
  CL3_Verify_Cached_GuardsC_1 CL3_Verify_Cached_GuardsC_2 CL3_Verify_Cached_GuardsC_3
  CL3_Verify_Cached_GuardsC_4 CL3_Verify_Cached_GuardsC_5 CLT3_Cached_CheckerC CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.inferK_spec  Verify_Cached_BridgeC.lean:55 *)
Theorem CL_Cached_inferK_spec:
  !(env:CL_Env) (s0:CL_Cached_CState).
    CL_EnvWF env ==>
    (!(d:num) (e:CL_Expr).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Expr_WScoped d e ==>
       CL_Triple_CheckCM (CL_Cached_inferI CL_CheckMode_verified (CL_mkFEnv env) F CL_checkFuel F d e)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).inferType env d e) v /\
            CL_Expr_WScoped d v))
Proof
  ACCEPT_TAC (REWRITE_RULE [CL_Cached_opI_def] CL_Cached_opI_spec)
QED

(* Lean: ConLeche.Cached.defeqK_spec  Verify_Cached_BridgeC.lean:62 *)
Theorem CL_Cached_defeqK_spec:
  !(env:CL_Env) (s0:CL_Cached_CState).
    CL_EnvWF env ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_defeqI CL_CheckMode_verified (CL_mkFEnv env) F CL_checkFuel d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).isDefEq env d a b) v))
Proof
  ACCEPT_TAC (REWRITE_RULE [CL_Cached_opB_def] CL_Cached_opB_spec)
QED

(* Lean: ConLeche.Cached.opSIxC_spec  Verify_Cached_BridgeC.lean:70 *)
Theorem CL_Cached_opSIxC_spec:
  !(env:CL_Env) (s0:CL_Cached_CState).
    CL_EnvWF env ==>
    (!(d:num) (i:CL_Expr).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM (CL_Cached_opSIxC CL_CheckMode_verified (CL_mkFEnv env) d i)
         (\(s:CL_Cached_CState). s = s0)
         (\(u:CL_Level) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).ensureSort env d i) u))
Proof
  REWRITE_TAC [CL_Cached_opSIxC_def] >>
  ACCEPT_TAC (REWRITE_RULE [CL_Cached_opS_def] CL_Cached_opS_spec)
QED

Theorem bridge_fueled_mono:
  CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e) /\
  CL_FueledM_ok ((CL_fueledOpsM mode).ensureSort env d e)
Proof
  simp [CL_FueledM_ok_def, CL_fueledOpsM_def] >>
  metis_tac [CL_inferTypeCore_mono, CL_ensureSortCore_mono]
QED

(* Lean: ConLeche.Cached.checkConstantValC_spec  Verify_Cached_BridgeC.lean:79 *)
Theorem CL_Cached_checkConstantValC_spec:
  !(env:CL_Env) (s0:CL_Cached_CState).
    CL_EnvWF env ==>
    (!(cv:CL_ConstantVal) (a:bool) (b:bool) (c:bool).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM (CL_Cached_checkConstantValC CL_CheckMode_verified (CL_mkFEnv env) cv a b c)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs (CL_checkConstantVal_FueledM (CL_fueledOpsM CL_CheckMode_verified) env cv a b c)
              v /\
            CL_Expr_WScoped 0 cv.type))
Proof
  simp [CL_Triple_CheckCM_run] >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  simp [CL_Cached_checkConstantValC_def, CL_StateT_bind_throw,
        CL_mkFEnv_findQ, CL_Expr_allLevelParamsDefinedC_spec,
        CL_Cached_constsResolveFC_spec, CL_FEnv_ok_mkFEnv, CL_constsResolveF_eq] >>
  rpt (COND_CASES_TAC >> simp [CL_StateT_throw_apply]) >>
  simp [CL_StateT_bind_ok, CL_StateT_pure_apply] >> strip_tac >>
  ‘CL_Expr_WScoped 0 cv.type’ by metis_tac [CL_Cached_wscoped_of_hasFvar_false] >>
  drule_all (BETA_RULE (REWRITE_RULE [CL_Triple_CheckCM_run] CL_Cached_inferK_spec)) >>
  strip_tac >>
  drule_all (BETA_RULE (REWRITE_RULE [CL_Triple_CheckCM_run] CL_Cached_opSIxC_spec)) >>
  strip_tac >>
  simp [CL_checkConstantVal_FueledM_def] >>
  irule CL_Cached_Runs_bind >>
  simp [bridge_fueled_mono, CL_FueledM_ok_pure, CL_FueledM_ok_bind] >>
  qexists_tac ‘jsty’ >> simp [] >>
  irule CL_Cached_Runs_bind >> simp [bridge_fueled_mono, CL_FueledM_ok_pure] >>
  qexists_tac ‘xu’ >> simp [CL_Cached_Runs_pure]
QED
