Theory CL3_Verify_Cached_BridgeCS1_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_Env CL_Verify_Shift_1
  CLT3_Cached_CheckerC CLT_Kernel_Env CLT3_Kernel_Checker CLT_Kernel_ExprOps CLT3_Kernel_CoreDefs
  CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Cached_StateC CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BridgeDecl_1
  CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5
  CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9
  CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13
  CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17
  CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Kernel_Checker_1 CL3_Verify_BridgeWfImp_1
  CL3_Verify_Cached_SimCS_1 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3
  CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_BridgeCS1_1
  CL3_Verify_Cached_BridgeCS1_2 CL3_Verify_Cached_BridgeCS1_3 CL3_Verify_Cached_BridgeCS1_4
  CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem divModCerts_fueledOps_ok:
  CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e) /\
  CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d a b)
Proof
  simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
  metis_tac [CL_inferTypeCore_mono, CL_isDefEqCore_mono]
QED

Theorem divModCerts_fueled_ok:
  !stmts proofs.
    CL_FueledM_ok
      (CL_checkDivModCerts_FueledM (CL_fueledOpsM mode) env c annVal stmts proofs)
Proof
  Induct_on `stmts`
  >- (Cases >> simp [Once CL_checkDivModCerts_FueledM_def, CL_FueledM_ok_pure]) >>
  Cases >> Cases >>
  simp [Once CL_checkDivModCerts_FueledM_def, CL_FueledM_ok_pure] >>
  IF_CASES_TAC >> simp [CL_FueledM_ok_pure] >>
  irule CL_FueledM_ok_bind >> simp [divModCerts_fueledOps_ok] >>
  gen_tac >> irule CL_FueledM_ok_bind >> simp [divModCerts_fueledOps_ok] >>
  Cases >> simp [CL_FueledM_ok_pure]
QED

Theorem divModCerts_fueled_if_ok:
  CL_FueledM_ok (if b then m else n) <=>
  (if b then CL_FueledM_ok m else CL_FueledM_ok n)
Proof
  Cases_on `b` >> simp []
QED

(* Lean: ConLeche.Cached.checkDivModCertsS_spec  Verify_Cached_BridgeCS1.lean:109 *)
Theorem CL_Cached_checkDivModCertsS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(c:CL_Name) (annVal:CL_Expr).
       ~CL_Expr_hasFvar annVal ==>
       (!(stmts:(CL_Expr list # CL_Expr) list) (proofs:CL_Expr list).
          (!(st:CL_Expr list # CL_Expr).
             MEM st stmts ==>
             (!(hyp:CL_Expr). MEM hyp (FST st) ==> CL_Expr_wscopedB 2 hyp) /\ CL_Expr_wscopedB 4 (SND st)) ==>
          (!(s0:CL_Cached_CState).
             CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
             CL_Triple_CheckCM
               (CL_checkDivModCerts_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env
                  c
                  annVal
                  stmts
                  proofs)
               (\(s:CL_Cached_CState). s = s0)
               (\(v:bool) (s':CL_Cached_CState).
                  CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                  CL_Cached_Runs
                    (CL_checkDivModCerts_FueledM (CL_fueledOpsM CL_CheckMode_verified) env c annVal stmts
                       proofs)
                    v))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Induct_on `stmts`
  >- (Cases >> simp [Once CL_checkDivModCerts_CheckCM_def,
                     Once CL_checkDivModCerts_FueledM_def, CL_Triple_CheckCM_run,
                     CL_StateT_pure_apply, CL_Cached_Runs_pure]) >>
  Cases >> Cases >>
  simp [Once CL_checkDivModCerts_CheckCM_def,
        Once CL_checkDivModCerts_FueledM_def, CL_Triple_CheckCM_run,
        CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  rpt (gen_tac ORELSE disch_tac) >>
  IF_CASES_TAC >> gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  gvs [CL_StateT_bind_ok, CL_StateT_if_apply] >>
  rename1 `CL_divModCertGuard env c annVal hyps eqE proof` >>
  rename1 `((CL_Cached_sharedOpsC _ _).inferType _ _ _) s0 = CL_Except_ok (tp, sInfer)` >>
  rename1 `((CL_Cached_sharedOpsC _ _).isDefEq _ _ tp _) sInfer = CL_Except_ok (equal, sEq)` >>
  qabbrev_tac `applied = CL_divModCertApplied (CL_Expr_substConstAll c annVal proof)
                             (MAP (CL_Expr_substConst0 c annVal) hyps)` >>
  `(!hyp. MEM hyp hyps ==> CL_Expr_wscopedB 2 hyp) /\ CL_Expr_wscopedB 4 eqE` by
    (first_x_assum (qspec_then `(hyps,eqE)` mp_tac) >> simp []) >>
  `CL_Expr_WScoped 4 applied` by
    (qunabbrev_tac `applied` >> irule CL_Cached_divModCertApplied_wscoped >>
     metis_tac []) >>
  `CL_Expr_WScoped 4 (CL_Expr_substConst0 c annVal eqE)` by
    (irule CL_Expr_WScoped_of_wscopedB >> irule CL_wscopedB_substConst0 >>
     metis_tac []) >>
  first_assum (qspecl_then [`4`, `applied`, `s0`] mp_tac o
               MATCH_MP CL_Cached_inferS_spec) >>
  simp [CL_Triple_CheckCM_run] >> strip_tac >>
  first_assum (qspecl_then [`4`, `tp`, `CL_Expr_substConst0 c annVal eqE`, `sInfer`] mp_tac o
               MATCH_MP CL_Cached_defeqS_spec) >>
  simp [CL_Triple_CheckCM_run] >> strip_tac >>
  `CL_Cached_CSOK CL_CheckMode_verified F env s' /\
   CL_Cached_Runs
     (if equal then CL_checkDivModCerts_FueledM (CL_fueledOpsM CL_CheckMode_verified)
                      env c annVal stmts t else CL_FueledM_pure F) v` by
    (Cases_on `equal` >>
     gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure, CL_Triple_CheckCM_run] >> metis_tac []) >>
  conj_tac >- simp [] >>
  irule CL_Cached_Runs_bind >>
  simp [divModCerts_fueledOps_ok, divModCerts_fueled_ok, CL_FueledM_ok_pure,
        divModCerts_fueled_if_ok, CL_FueledM_ok_bind] >>
  qexists_tac `tp` >> simp [] >>
  irule CL_Cached_Runs_bind >>
  simp [divModCerts_fueledOps_ok, divModCerts_fueled_ok, CL_FueledM_ok_pure,
        divModCerts_fueled_if_ok] >>
  qexists_tac `equal` >> simp []
QED
