Theory CL3_Verify_Cached_GenRecC_22
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT_Kernel_ExprOps CLT_Kernel_Env CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT_Kernel_Level CLT_Verify_Shift
  CLT3_Cached_StateC CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_RecCheck CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_CheckerBase_1 CL3_Verify_BridgeDecl_1
  CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5
  CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9
  CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13
  CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17
  CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Kernel_Inductives_GenRec_1 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Cached_CheckerC_1
  CL3_Kernel_DeclCheck_1 CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2 CL3_Verify_Cached_GenRecC_3
  CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5 CL3_Verify_Cached_GenRecC_6
  CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8 CL3_Verify_Cached_GenRecC_9
  CL3_Verify_Mono_3
  CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11 CL3_Verify_Cached_GenRecC_12
  CL3_Verify_Cached_GenRecC_13 CL3_Verify_Cached_GenRecC_14 CL3_Verify_Cached_GenRecC_15
  CL3_Verify_Cached_GenRecC_16 CL3_Verify_Cached_GenRecC_17 CL3_Verify_Cached_GenRecC_18
  CL3_Verify_Cached_GenRecC_19 CL3_Verify_Cached_GenRecC_20 CL3_Verify_Cached_GenRecC_21
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.classRuleCheckS_spec  Verify_Cached_GenRecC.lean:657 *)
Theorem CL_Cached_classRuleCheckS_spec:
  !(envR:CL_Env).
    CL_EnvWF envR ==>
    (!(envT:CL_Env) (cvR:CL_ConstantVal) (n:num) (gen:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOKAll CL_CheckMode_verified s0 ==>
       CL_Triple_CheckCM
         (CL_classRuleCheck_CheckCM (CL_Cached_sharedOpsRuleR CL_CheckMode_verified (CL_mkFEnv envR))
            (CL_mkFEnv envT)
            (CL_mkFEnv envR)
            cvR
            n
            gen)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOKAll CL_CheckMode_verified s' /\
            CL_Cached_Runs
              (CL_classRuleCheck_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv envT)
                 (CL_mkFEnv envR)
                 cvR
                 n
                 gen)
              v))
Proof
  simp [CL_Triple_CheckCM_run] >> rpt (gen_tac ORELSE disch_tac) >>
  Cases_on ‘CL_Expr_looseBVarsBounded 0 gen /\ ~CL_Expr_hasFvar gen’ >>
  Cases_on ‘CL_Expr_allLevelParamsDefined cvR.levelParams gen’ >>
  Cases_on ‘CL_Expr_constsResolveF (CL_mkFEnv envR) gen’ >>
  gvs [CL_classRuleCheck_CheckCM_def, CL_classRuleCheck_FueledM_def,
       CL_StateT_bind_ok, CL_StateT_throw_apply] >>
  namedCases_on ‘CL_Expr_stripLams n gen’ ["", "p"] >>
  gvs [CL_unwrapOr_def, CL_unwrapOr_FueledM_def, CL_StateT_bind_ok,
       CL_StateT_throw_apply, CL_StateT_pure_apply] >>
  PairCases_on ‘p’ >> gvs [] >>
  Cases_on ‘EVERY (\b. CL_Expr_constsResolveF (CL_mkFEnv envT) b) p0’ >>
  gvs [CL_StateT_throw_apply, CL_StateT_pure_apply] >>
  ‘CL_Expr_WScoped 0 gen’ by (irule CL_Cached_wscoped_of_closed >> simp []) >>
  drule_all (SIMP_RULE (srw_ss ()) [CL_Triple_CheckCM_run] CL_Cached_ruleR_infer_spec) >> strip_tac >>
  gvs [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_FueledM_pure_def,
       CL_Except_bind_ok] >>
  TRY (qexists_tac ‘FF’ >> simp [])
QED

(* Lean: ConLeche.Cached.classRuleOkS_spec  Verify_Cached_GenRecC.lean:673 *)
Theorem CL_Cached_classRuleOkS_spec:
  !(envR:CL_Env).
    CL_EnvWF envR ==>
    (!(envT:CL_Env) (cvR:CL_ConstantVal) (n:num) (gen:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOKAll CL_CheckMode_verified s0 ==>
       CL_Triple_CheckCM
         (CL_classRuleOk_CheckCM (CL_Cached_sharedOpsRuleR CL_CheckMode_verified (CL_mkFEnv envR))
            (CL_mkFEnv envT)
            (CL_mkFEnv envR)
            cvR
            n
            gen)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOKAll CL_CheckMode_verified s' /\
            CL_Cached_Runs
              (CL_classRuleOk_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv envT) (CL_mkFEnv envR)
                 cvR
                 n
                 gen)
              v))
Proof
  simp [CL_Triple_CheckCM_run] >> rpt (gen_tac ORELSE disch_tac) >>
  gvs [CL_classRuleOk_CheckCM_def, CL_classRuleOk_FueledM_def,
       CL_StateT_bind_ok, CL_StateT_pure_apply] >>
  drule_all (SIMP_RULE (srw_ss ()) [CL_Triple_CheckCM_run] CL_Cached_classRuleCheckS_spec) >> strip_tac >>
  gvs [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_FueledM_pure_def,
       CL_Except_bind_ok] >>
  TRY (qexists_tac ‘FF’ >> simp [])
QED

Theorem CL_GenRecC_fueled_pure_bind:
  CL_FueledM_bind (CL_FueledM_pure a) k = k a
Proof
  simp [FUN_EQ_THM, CL_FueledM_bind_def, CL_FueledM_pure_def, CL_Except_bind_simps]
QED

Theorem CL_GenRecC_fueled_infer_ok:
  CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e)
Proof
  simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >> metis_tac [CL_inferTypeCore_mono]
QED

Theorem CL_GenRecC_fueled_unwrap_ok:
  CL_FueledM_ok (CL_unwrapOr_FueledM o0 err)
Proof
  Cases_on ‘o0’ >> simp [CL_unwrapOr_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem CL_GenRecC_fueled_classRuleOk_ok:
  CL_FueledM_ok (CL_classRuleOk_FueledM (CL_fueledOpsM mode) feT feR cv n e)
Proof
  simp [CL_classRuleOk_FueledM_def, CL_classRuleCheck_FueledM_def] >>
  rpt (irule CL_FueledM_ok_bind >> conj_tac >> rpt gen_tac ORELSE
       CHANGED_TAC (simp [CL_FueledM_ok_pure, CL_FueledM_ok_throw,
                         CL_GenRecC_fueled_infer_ok, CL_GenRecC_fueled_unwrap_ok]) ORELSE
       IF_CASES_TAC) >>
  PairCases_on ‘a’ >> simp [CL_FueledM_ok_pure, CL_FueledM_ok_throw] >>
  IF_CASES_TAC >> simp [CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem CL_GenRecC_fueled_classRulesOk_ok:
  !xs. CL_FueledM_ok (CL_classRulesOk_FueledM (CL_fueledOpsM mode) feT feR g recOf cv c xs)
Proof
  Induct >> rpt gen_tac >> simp [CL_classRulesOk_FueledM_def, CL_FueledM_ok_pure] >>
  rpt (irule CL_FueledM_ok_bind >> conj_tac >> rpt gen_tac ORELSE
       CHANGED_TAC (simp [CL_GenRecC_fueled_unwrap_ok, CL_GenRecC_fueled_classRuleOk_ok, CL_FueledM_ok_pure]))
QED

Theorem CL_GenRecC_fueled_classRecsRulesOk_ok:
  !cvs cs. CL_FueledM_ok (CL_classRecsRulesOk_FueledM (CL_fueledOpsM mode) feT feR g recOf cvs cs)
Proof
  Induct >> rpt gen_tac >> Cases_on ‘cs’ >> simp [CL_classRecsRulesOk_FueledM_def, CL_FueledM_ok_pure] >>
  rpt (irule CL_FueledM_ok_bind >> conj_tac >> rpt gen_tac ORELSE
       CHANGED_TAC (simp [CL_GenRecC_fueled_classRulesOk_ok, CL_FueledM_ok_pure]))
QED

(* Lean: ConLeche.Cached.classRulesOkS_spec  Verify_Cached_GenRecC.lean:687 *)
Theorem CL_Cached_classRulesOkS_spec:
  !(envR:CL_Env) (envT:CL_Env).
    CL_EnvWF envR ==>
    (!(g:CL_ClassGen) (recOf:num -> CL_Name option) (cvR:CL_ConstantVal) (c:num) (xs:CL_ClassCtor list) (s0:CL_Cached_CState).
       CL_Cached_CSOKAll CL_CheckMode_verified s0 ==>
       CL_Triple_CheckCM
         (CL_classRulesOk_CheckCM (CL_Cached_sharedOpsRuleR CL_CheckMode_verified (CL_mkFEnv envR))
            (CL_mkFEnv envT)
            (CL_mkFEnv envR)
            g
            recOf
            cvR
            c
            xs)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr list) (s':CL_Cached_CState).
            CL_Cached_CSOKAll CL_CheckMode_verified s' /\
            CL_Cached_Runs
              (CL_classRulesOk_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv envT)
                 (CL_mkFEnv envR)
                 g
                 recOf
                 cvR
                 c
                 xs)
              v))
Proof
  simp [CL_Triple_CheckCM_run] >> rpt gen_tac >> disch_tac >>
  ntac 4 gen_tac >> Induct >>
  simp [CL_classRulesOk_CheckCM_def, CL_classRulesOk_FueledM_def,
        CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  rpt (gen_tac ORELSE disch_tac) >>
  namedCases_on ‘CL_classGenRule g recOf (MAP CL_Level_param cvR.levelParams) c h’ ["", "gen"] >>
  gvs [CL_unwrapOr_def, CL_unwrapOr_FueledM_def, CL_StateT_bind_ok,
       CL_StateT_pure_apply, CL_StateT_throw_apply, CL_GenRecC_fueled_pure_bind] >>
  drule_all (SIMP_RULE (srw_ss ()) [CL_Triple_CheckCM_run] CL_Cached_classRuleOkS_spec) >> strip_tac >>
  qpat_x_assum ‘!s0. _’ drule_all >> strip_tac >>
  simp [] >> irule CL_Cached_Runs_bind >>
  simp [CL_GenRecC_fueled_classRuleOk_ok, CL_FueledM_ok_bind,
        CL_GenRecC_fueled_classRulesOk_ok, CL_FueledM_ok_pure] >>
  first_assum (irule_at Any) >> irule CL_Cached_Runs_bind >>
  simp [CL_GenRecC_fueled_classRulesOk_ok, CL_FueledM_ok_pure, CL_Cached_Runs_pure] >>
  first_assum (irule_at Any) >> simp [CL_Cached_Runs_pure]
QED

(* Lean: ConLeche.Cached.classRecsRulesOkS_spec  Verify_Cached_GenRecC.lean:708 *)
Theorem CL_Cached_classRecsRulesOkS_spec:
  !(envR:CL_Env) (envT:CL_Env) (g:CL_ClassGen) (recOf:num -> CL_Name option) (cvs:CL_ConstantVal list) (cs:num list) (s0:CL_Cached_CState).
    CL_EnvWF envR ==>
    CL_Cached_CSOKAll CL_CheckMode_verified s0 ==>
    CL_Triple_CheckCM
      (CL_classRecsRulesOk_CheckCM (CL_Cached_sharedOpsRuleR CL_CheckMode_verified (CL_mkFEnv envR))
         (CL_mkFEnv envT)
         (CL_mkFEnv envR)
         g
         recOf
         cvs
         cs)
      (\(s:CL_Cached_CState). s = s0)
      (\(v:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (s':CL_Cached_CState).
         CL_Cached_CSOKAll CL_CheckMode_verified s' /\
         CL_Cached_Runs
           (CL_classRecsRulesOk_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv envT)
              (CL_mkFEnv envR)
              g
              recOf
              cvs
              cs)
           v)
Proof
  simp [CL_Triple_CheckCM_run] >> ntac 4 gen_tac >> Induct >>
  gen_tac >> Cases_on ‘cs’ >>
  simp [CL_classRecsRulesOk_CheckCM_def, CL_classRecsRulesOk_FueledM_def,
        CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  rpt (gen_tac ORELSE disch_tac) >> gvs [CL_StateT_bind_ok, CL_StateT_pure_apply] >>
  drule_all (SIMP_RULE (srw_ss ()) [CL_Triple_CheckCM_run] CL_Cached_classRulesOkS_spec) >> strip_tac >>
  qpat_x_assum ‘!cs s0. _’ drule_all >> strip_tac >>
  simp [] >> irule CL_Cached_Runs_bind >>
  simp [CL_GenRecC_fueled_classRulesOk_ok, CL_FueledM_ok_bind,
        CL_GenRecC_fueled_classRecsRulesOk_ok, CL_FueledM_ok_pure] >>
  first_assum (irule_at Any) >> irule CL_Cached_Runs_bind >>
  simp [CL_GenRecC_fueled_classRecsRulesOk_ok, CL_FueledM_ok_pure, CL_Cached_Runs_pure] >>
  first_assum (irule_at Any) >> simp [CL_Cached_Runs_pure]
QED
