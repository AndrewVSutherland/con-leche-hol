Theory CL3_Verify_Cached_BridgeCS1_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT3_Kernel_TrustAxioms CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT3_Cached_CheckerC CLT_Kernel_Env
  CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT_Kernel_Level CLT_Verify_Shift CLT3_Cached_StateC
  CL_Verify_Shift_1 CLT3_Kernel_Checker CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2
  CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6
  CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10
  CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14
  CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18
  CL3_Verify_BridgeDecl_19 CL3_Kernel_TrustAxioms_1 CL3_Verify_Cached_SimCS_1 CL3_Kernel_Checker_1
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_BridgeCS1_1 CL3_Verify_Cached_BridgeCS1_2
  CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem bridge_defeq_run[local]:
  CL_EnvWF env /\ CL_Cached_CSOK CL_CheckMode_verified F env s /\
  CL_Expr_WScoped d a /\ CL_Expr_WScoped d b /\
  (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)).isDefEq env d a b s =
    CL_Except_ok (v, s') ==>
  CL_Cached_CSOK CL_CheckMode_verified F env s' /\
  CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).isDefEq env d a b) v
Proof
  metis_tac [SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run] CL_Cached_defeqS_spec]
QED

Theorem bridge_defeq_ok[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d a b)
Proof
  simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
  metis_tac [CL_isDefEqCore_mono]
QED

Theorem bridge_runs_bind[local]:
  !a. CL_FueledM_ok m /\ CL_FueledM_ok (k a) /\
  CL_Cached_Runs m a /\ CL_Cached_Runs (k a) b ==>
  CL_Cached_Runs (CL_FueledM_bind m k) b
Proof
  rw [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_Except_bind_ok,
      CL_FueledM_ok_def] >>
  qexists_tac `MAX FF FF'` >> qexists_tac `a` >>
  `FF <= MAX FF FF' /\ FF' <= MAX FF FF'` by
    (rw [MAX_DEF] >> decide_tac) >>
  metis_tac []
QED

(* Lean: ConLeche.Cached.checkReducePinS_spec  Verify_Cached_BridgeCS1.lean:61 *)
Theorem CL_Cached_checkReducePinS_spec:
  !(env:CL_Env) (s0:CL_Cached_CState).
    CL_EnvWF env ==>
    (!(env2:CL_Env) (c:CL_Name) (value:CL_Expr).
       ~CL_Expr_hasFvar value ==>
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_checkReducePin_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env env2 c
            value)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs
              (CL_checkReducePin_FueledM (CL_fueledOpsM CL_CheckMode_verified) env env2 c value)
              v))
Proof
  rw [CL_Triple_CheckCM_run, CL_checkReducePin_CheckCM_def] >>
  Cases_on `CL_reduceStoredOk env2 c /\ CL_reduceElemOk env c` >>
  Cases_on `CL_reducePinGuard env c` >>
  gvs [CL_StateT_throw_apply, CL_StateT_bind_ok] >>
  Cases_on `okPin` >> gvs [CL_StateT_throw_apply, CL_StateT_bind_ok] >>
  Cases_on `ok` >> gvs [CL_StateT_throw_apply, CL_StateT_pure_apply] >>
  `CL_Expr_WScoped 0 (CL_reduceDeclPin c)` by
    fs [CL_reducePinGuard_def, CL_Cached_wscoped_of_hasFvar_false] >>
  `CL_Expr_WScoped 0 value /\ CL_Expr_WScoped 1 value` by
    simp [CL_Cached_wscoped_of_hasFvar_false] >>
  `CL_Expr_WScoped 1 (CL_reduceCertVar c)` by
    simp [CL_Cached_wscoped_reduceCertVar] >>
  `CL_Expr_WScoped 1 (CL_Expr_app value (CL_reduceCertVar c))` by
    simp [CL_Expr_WScoped_def] >>
  rename1 `(CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)).isDefEq
    env 0 value (CL_reduceDeclPin c) s0 = CL_Except_ok (T, mid)` >>
  `CL_Cached_CSOK CL_CheckMode_verified F env mid /\
   CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).isDefEq env 0 value (CL_reduceDeclPin c)) T` by
     metis_tac [bridge_defeq_run] >>
  rename1 `(CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)).isDefEq
    env 1 (CL_Expr_app value (CL_reduceCertVar c)) (CL_reduceCertVar c) mid =
             CL_Except_ok (T, out)` >>
  `CL_Cached_CSOK CL_CheckMode_verified F env out /\
   CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).isDefEq env 1
                     (CL_Expr_app value (CL_reduceCertVar c)) (CL_reduceCertVar c)) T` by
     metis_tac [bridge_defeq_run] >>
  simp [CL_checkReducePin_FueledM_def] >>
  irule (Q.ISPEC `T` bridge_runs_bind) >> simp [bridge_defeq_ok, CL_FueledM_ok_bind,
    CL_FueledM_ok_pure, CL_FueledM_ok_throw, FORALL_BOOL] >>
  irule (Q.ISPEC `T` bridge_runs_bind) >>
  simp [bridge_defeq_ok, CL_FueledM_ok_pure, CL_Cached_Runs_pure]
QED

Theorem bridge_wscoped[local]:
  !e d. CL_Expr_wscopedB d e <=> CL_Expr_WScoped d e
Proof
  Induct >> simp [CL_Expr_wscopedB_def, CL_Expr_WScoped_def, CONJ_ASSOC]
QED

Theorem bridge_certify_ok[local]:
  !eqs. CL_FueledM_ok (CL_certifyNatEqs_FueledM (CL_fueledOpsM mode) env eqs)
Proof
  Induct >> simp [CL_certifyNatEqs_FueledM_def, CL_FueledM_ok_pure] >>
  rw [] >> irule CL_FueledM_ok_bind >>
  simp [bridge_defeq_ok, CL_FueledM_ok_pure, FORALL_BOOL]
QED

(* Lean: ConLeche.Cached.certifyNatEqsS_spec  Verify_Cached_BridgeCS1.lean:72 *)
Theorem CL_Cached_certifyNatEqsS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(eqs:(CL_Expr # CL_Expr) list).
       (!(eq:CL_Expr # CL_Expr). MEM eq eqs ==> CL_Expr_wscopedB 2 (FST eq) /\ CL_Expr_wscopedB 2 (SND eq)) ==>
       (!(s0:CL_Cached_CState).
          CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
          CL_Triple_CheckCM
            (CL_certifyNatEqs (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env eqs)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:bool) (s':CL_Cached_CState).
               CL_Cached_CSOK CL_CheckMode_verified F env s' /\
               CL_Cached_Runs (CL_certifyNatEqs_FueledM (CL_fueledOpsM CL_CheckMode_verified) env eqs) v)))
Proof
  gen_tac >> disch_tac >> Induct_on `eqs` >>
  simp [CL_Triple_CheckCM_run, CL_certifyNatEqs_def, CL_certifyNatEqs_FueledM_def,
        CL_StateT_pure_apply, CL_Cached_Runs_pure, bridge_wscoped, DISJ_IMP_THM,
        FORALL_AND_THM, CL_StateT_bind_ok] >>
  rpt (GEN_TAC ORELSE DISCH_TAC) >> gvs [CL_Triple_CheckCM_run, bridge_wscoped] >>
  rename1 `(CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)).isDefEq
    env 2 (FST eq) (SND eq) s0 = CL_Except_ok (r, mid)` >>
  `CL_Cached_CSOK CL_CheckMode_verified F env mid /\
   CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).isDefEq env 2 (FST eq) (SND eq)) r` by
     metis_tac [bridge_defeq_run] >>
  Cases_on `r` >> gvs [CL_StateT_pure_apply] >-
   (rename1 `CL_certifyNatEqs _ env eqs mid = CL_Except_ok (v, out)` >>
    `CL_Cached_CSOK CL_CheckMode_verified F env out /\
     CL_Cached_Runs (CL_certifyNatEqs_FueledM (CL_fueledOpsM CL_CheckMode_verified) env eqs) v` by
       metis_tac [] >>
    simp [] >> irule (Q.ISPEC `T` bridge_runs_bind) >>
    simp [bridge_defeq_ok, bridge_certify_ok]) >>
  irule (Q.ISPEC `F` bridge_runs_bind) >>
  simp [bridge_defeq_ok, CL_FueledM_ok_pure, CL_Cached_Runs_pure]
QED
