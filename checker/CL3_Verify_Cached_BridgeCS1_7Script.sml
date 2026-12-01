Theory CL3_Verify_Cached_BridgeCS1_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Cached_CheckerC
  CLT_Kernel_Env CLT_Kernel_ExprOps CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT_Verify_Shift
  CLT3_Cached_StateC CLT_Kernel_CoreDefs CLT3_Kernel_NatOpPinSet CLT3_Kernel_Checker CLT3_Kernel_Name
  CL3_Verify_Mono_3
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
  CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4
  CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8
  CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12
  CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16
  CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Verify_Cached_SimCS_1
  CL3_Kernel_Checker_1 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3
  CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_BridgeWfImp_1
  CL3_Verify_Cached_BridgeCS1_1 CL3_Verify_Cached_BridgeCS1_2 CL3_Verify_Cached_BridgeCS1_3
  CL3_Verify_Cached_BridgeCS1_4 CL3_Verify_Cached_BridgeCS1_5 CL3_Verify_Cached_BridgeCS1_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem bridge_pure:
  CL_Triple_CheckCM (CL_StateT_pure a) (\t. t = s)
    (\v t. CL_Cached_CSOK CL_CheckMode_verified F env t /\ CL_Cached_Runs (CL_FueledM_pure a) v) <=>
  CL_Cached_CSOK CL_CheckMode_verified F env s
Proof
  simp [CL_Triple_CheckCM_run, CL_StateT_pure_apply, CL_Cached_Runs_pure_eq]
QED

Theorem bridge_throw:
  CL_Triple_CheckCM (CL_StateT_throw e) P Q
Proof
  simp [CL_Triple_CheckCM_def, CL_StateT_throw_apply]
QED

Theorem bridge_bind:
  CL_FueledM_ok x /\ (!a. CL_FueledM_ok (f a)) /\
  CL_Triple_CheckCM m (\t. t = s) (\a t. CL_Cached_CSOK CL_CheckMode_verified F env t /\ CL_Cached_Runs x a) /\
  (!a t. CL_Cached_CSOK CL_CheckMode_verified F env t ==> CL_Triple_CheckCM (k a) (\u. u = t)
    (\v u. CL_Cached_CSOK CL_CheckMode_verified F env u /\ CL_Cached_Runs (f a) v)) ==>
  CL_Triple_CheckCM (CL_StateT_bind m k) (\t. t = s)
    (\v t. CL_Cached_CSOK CL_CheckMode_verified F env t /\ CL_Cached_Runs (CL_FueledM_bind x f) v)
Proof
  rw [CL_Triple_CheckCM_run, CL_StateT_bind_ok] >>
  res_tac >> metis_tac [CL_Cached_Runs_bind]
QED

Theorem bridge_defeq_ok[simp]:
  CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d a b)
Proof
  simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
  metis_tac [CL_isDefEqCore_mono]
QED

Theorem bridge_type_ok[simp]:
  CL_FueledM_ok (CL_checkTypePins_FueledM (CL_fueledOpsM mode) env tps)
Proof
  Induct_on `tps` >> simp [CL_checkTypePins_FueledM_def, CL_FueledM_ok_pure] >>
  rpt gen_tac >> match_mp_tac CL_FueledM_ok_bind >> simp [] >>
  Cases >> simp [CL_FueledM_ok_pure]
QED

(* Lean: ConLeche.Cached.checkTypePinsS_spec  Verify_Cached_BridgeCS1.lean:170 *)
Theorem CL_Cached_checkTypePinsS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(tps:(CL_Name # CL_Expr) list).
       (!(p:CL_Name # CL_Expr).
          MEM p tps ==> ~CL_Expr_hasFvar (CL_typePinStored env (FST p)) /\ ~CL_Expr_hasFvar (SND p)) ==>
       (!(s0:CL_Cached_CState).
          CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
          CL_Triple_CheckCM
            (CL_checkTypePins_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env tps)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:bool) (s':CL_Cached_CState).
               CL_Cached_CSOK CL_CheckMode_verified F env s' /\
               CL_Cached_Runs (CL_checkTypePins_FueledM (CL_fueledOpsM CL_CheckMode_verified) env tps) v)))
Proof
  gen_tac >> strip_tac >> Induct_on `tps` >-
    (simp [CL_checkTypePins_CheckCM_def, CL_checkTypePins_FueledM_def, bridge_pure]) >>
  simp [CL_checkTypePins_CheckCM_def, CL_checkTypePins_FueledM_def] >>
  rpt strip_tac >> match_mp_tac bridge_bind >> simp [] >> rpt conj_tac
  >- (Cases >> simp [CL_FueledM_ok_pure])
  >- (irule CL_Cached_defeqS_spec >> metis_tac [MEM, CL_Cached_wscoped_of_hasFvar_false])
  >- (Cases >> simp [bridge_pure] >> metis_tac [MEM])
QED

Theorem bridge_infer_ok[simp]:
  CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e)
Proof
  simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
  metis_tac [CL_inferTypeCore_mono]
QED

Theorem bridge_cert_ok[simp]:
  !stmts proofs. CL_FueledM_ok (CL_checkDivModCerts_FueledM (CL_fueledOpsM mode) env c value stmts proofs)
Proof
  Induct >- (Cases >> simp [CL_checkDivModCerts_FueledM_def, CL_FueledM_ok_pure]) >>
  rpt gen_tac >>
  rename1 `CL_FueledM_ok (CL_checkDivModCerts_FueledM _ _ _ _ (st :: _) ps)` >>
  PairCases_on `st` >> Cases_on `ps` >>
  simp [CL_checkDivModCerts_FueledM_def, CL_FueledM_ok_pure] >> IF_CASES_TAC >>
  simp [CL_FueledM_ok_pure] >>
  match_mp_tac CL_FueledM_ok_bind >> simp [] >> gen_tac >>
  match_mp_tac CL_FueledM_ok_bind >> simp [] >>
  Cases >> simp [CL_FueledM_ok_pure]
QED

(* Lean: ConLeche.Cached.checkDivModPinAtS_spec  Verify_Cached_BridgeCS1.lean:191 *)
Theorem CL_Cached_checkDivModPinAtS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(c:CL_Name).
       MEM c CL_natDivModNames ==>
       (!(value':CL_Expr).
          ~CL_Expr_hasFvar value' ==>
          (!(ps:CL_NatOpPinSet).
             CL_divModPinGuard ps env c /\ CL_divModCertsGuard ps env c value' ==>
             (!(s0:CL_Cached_CState).
                CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
                CL_Triple_CheckCM
                  (CL_checkDivModPinAt_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
                     env
                     c
                     value'
                     ps)
                  (\(s:CL_Cached_CState). s = s0)
                  (\(v:bool) (s':CL_Cached_CState).
                     CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                     CL_Cached_Runs
                       (CL_checkDivModPinAt_FueledM (CL_fueledOpsM CL_CheckMode_verified) env c value' ps)
                       v)))))
Proof
  rpt strip_tac >> simp [CL_checkDivModPinAt_CheckCM_def, CL_checkDivModPinAt_FueledM_def] >>
  match_mp_tac bridge_bind >> simp [] >> rpt conj_tac
  >- (Cases >> simp [CL_FueledM_ok_pure] >>
      match_mp_tac CL_FueledM_ok_bind >> simp [] >> Cases >> simp [CL_FueledM_ok_pure])
  >- (irule CL_Cached_checkTypePinsS_spec >> simp [] >>
      metis_tac [CL_Cached_divModTypePins_hasFvar])
  >- (Cases >> simp [bridge_pure] >> rpt strip_tac >> match_mp_tac bridge_bind >> simp [] >> rpt conj_tac
      >- (Cases >> simp [CL_FueledM_ok_pure])
      >- (irule CL_Cached_defeqS_spec >>
          metis_tac [CL_Cached_wscoped_of_hasFvar_false, CL_Cached_divModDeclPin_hasFvar])
      >- (Cases >> simp [bridge_pure] >> rpt strip_tac >>
          irule CL_Cached_checkDivModCertsS_spec >> simp [] >> metis_tac [CL_divModCertStmts_wscopedB]))
QED

Theorem bridge_pin_at_ok[simp]:
  CL_FueledM_ok (CL_checkDivModPinAt_FueledM (CL_fueledOpsM mode) env c value ps)
Proof
  simp [CL_checkDivModPinAt_FueledM_def] >>
  rpt gen_tac >> match_mp_tac CL_FueledM_ok_bind >> simp [] >>
  Cases >> simp [CL_FueledM_ok_pure] >>
  rpt gen_tac >> match_mp_tac CL_FueledM_ok_bind >> simp [] >>
  Cases >> simp [CL_FueledM_ok_pure]
QED

Theorem bridge_loop_ok[simp]:
  !pss tried. CL_FueledM_ok (CL_checkDivModPinLoop_FueledM (CL_fueledOpsM mode) env c value pss tried)
Proof
  Induct >> simp [CL_checkDivModPinLoop_FueledM_def, CL_FueledM_ok_throw] >>
  rpt gen_tac >> IF_CASES_TAC >> simp [] >>
  rpt gen_tac >> match_mp_tac CL_FueledM_ok_bind >> simp [] >>
  Cases >> simp [CL_FueledM_ok_pure]
QED

(* Lean: ConLeche.Cached.checkDivModPinLoopS_spec  Verify_Cached_BridgeCS1.lean:206 *)
Theorem CL_Cached_checkDivModPinLoopS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(c:CL_Name).
       MEM c CL_natDivModNames ==>
       (!(value':CL_Expr).
          ~CL_Expr_hasFvar value' ==>
          (!(pss:CL_NatOpPinSet list) (tried:CL_String list) (s0:CL_Cached_CState).
             CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
             CL_Triple_CheckCM
               (CL_checkDivModPinLoop_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
                  env
                  c
                  value'
                  pss
                  tried)
               (\(s:CL_Cached_CState). s = s0)
               (\(v:unit) (s':CL_Cached_CState).
                  CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                  CL_Cached_Runs
                    (CL_checkDivModPinLoop_FueledM (CL_fueledOpsM CL_CheckMode_verified) env c value' pss
                       tried)
                    v))))
Proof
  gen_tac >> disch_tac >> gen_tac >> disch_tac >> gen_tac >> disch_tac >> Induct_on `pss` >-
    simp [CL_checkDivModPinLoop_CheckCM_def, CL_Triple_CheckCM_run, CL_StateT_throw_apply] >>
  rpt strip_tac >>
  rename1 `CL_Triple_CheckCM (CL_checkDivModPinLoop_CheckCM _ _ _ _ (ps :: _) _) _ _` >>
  Cases_on `CL_divModPinGuard ps env c /\ CL_divModCertsGuard ps env c value'` >>
  fs [Excl "one", CL_checkDivModPinLoop_CheckCM_def, CL_checkDivModPinLoop_FueledM_def]
  >- (match_mp_tac bridge_bind >> simp [Excl "one"] >> rpt conj_tac
      >- (Cases >> simp [CL_FueledM_ok_pure])
      >- (irule CL_Cached_checkDivModPinAtS_spec >> simp [Excl "one"])
      >- (Cases >> simp [Excl "one", bridge_pure] >> metis_tac [])) >>
  metis_tac []
QED

(* Lean: ConLeche.Cached.checkDivModPinS_spec  Verify_Cached_BridgeCS1.lean:233 *)
Theorem CL_Cached_checkDivModPinS_spec:
  !(pins:CL_NatOpPinSet list) (env:CL_Env) (s0:CL_Cached_CState).
    CL_EnvWF env ==>
    (!(env2:CL_Env) (c:CL_Name).
       MEM c CL_natDivModNames ==>
       (!(cv':CL_ConstantVal) (v':CL_Expr) (h':CL_ReducibilityHint).
          CL_Env_findQ env2 c = SOME (CL_ConstantInfo_defnInfo cv' v' h') ==> ~CL_Expr_hasFvar v') ==>
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_checkDivModPin_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) pins env
            env2
            c)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs (CL_checkDivModPin_FueledM (CL_fueledOpsM CL_CheckMode_verified) pins env env2 c)
              v))
Proof
  rpt strip_tac >> simp [Excl "one", CL_checkDivModPin_CheckCM_def, CL_checkDivModPin_FueledM_def] >>
  IF_CASES_TAC >> simp [Excl "one", bridge_throw] >>
  Cases_on `CL_Env_findQ env2 c` >> simp [Excl "one", bridge_throw] >>
  Cases_on `x` >> simp [Excl "one", bridge_throw] >>
  irule CL_Cached_checkDivModPinLoopS_spec >> metis_tac []
QED
