Theory CL3_Verify_Cached_BridgeCS1_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT3_Kernel_Level CLT3_Kernel_TrustAxioms CLT3_Kernel_Basis_Names CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_Name CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT_Kernel_ExprOps CLT3_Cached_CheckerC CLT3_Kernel_CheckerBase CLT_Verify_EnvWF
  CLT_Kernel_Level CLT_Verify_Shift CLT3_Cached_StateC CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_BridgeDecl_1
  CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5
  CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9
  CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13
  CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17
  CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Kernel_CheckerBase_1 CL3_Verify_Cached_SimCS_1
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem checkConstantVal_guard_ok:
  ((if p then CL_StateT_throw e else m) s = CL_Except_ok r <=>
    ~p /\ m s = CL_Except_ok r) /\
  ((if p then m else CL_StateT_throw e) s = CL_Except_ok r <=>
    p /\ m s = CL_Except_ok r)
Proof
  Cases_on ‘p’ >> simp [CL_StateT_throw_apply]
QED

(* Lean: ConLeche.Cached.checkConstantValS_spec  Verify_Cached_BridgeCS1.lean:43 *)
Theorem CL_Cached_checkConstantValS_spec:
  !(env:CL_Env) (s0:CL_Cached_CState).
    CL_EnvWF env ==>
    (!(cv:CL_ConstantVal).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_checkConstantVal_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env cv F F
            F)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs (CL_checkConstantVal_FueledM (CL_fueledOpsM CL_CheckMode_verified) env cv F F F)
              v /\
            CL_Expr_WScoped 0 cv.type))
Proof
  rw [CL_Triple_CheckCM_run] >>
  qpat_x_assum ‘_ = CL_Except_ok _’ mp_tac >>
  simp [CL_checkConstantVal_CheckCM_def, LET_THM, CL_StateT_bind_throw,
        checkConstantVal_guard_ok, CL_StateT_bind_ok, CL_StateT_pure_apply] >>
  strip_tac >> gvs [] >>
  rename1 ‘_.inferType env 0 cv.type s0 = CL_Except_ok (ty, s1)’ >>
  rename1 ‘_.ensureSort env 0 ty s1 = CL_Except_ok (u, s2)’ >>
  ‘CL_Expr_WScoped 0 cv.type’ by metis_tac [CL_Cached_wscoped_of_hasFvar_false] >>
  ‘CL_Cached_CSOK CL_CheckMode_verified F env s1 /\
   CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).inferType env 0 cv.type) ty /\
   CL_Expr_WScoped 0 ty’ by
    (qspecl_then [‘0’, ‘cv.type’, ‘s0’] mp_tac
       (MATCH_MP CL_Cached_inferS_spec (ASSUME “CL_EnvWF env”)) >>
     simp [CL_Triple_CheckCM_run] >> metis_tac []) >>
  ‘CL_Cached_CSOK CL_CheckMode_verified F env s2 /\
   CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).ensureSort env 0 ty) u’ by
    (qspecl_then [‘0’, ‘ty’, ‘s1’] mp_tac
       (MATCH_MP CL_Cached_sortS_spec (ASSUME “CL_EnvWF env”)) >>
     simp [CL_Triple_CheckCM_run] >> metis_tac []) >>
  fs [CL_checkConstantVal_FueledM_def, LET_THM, CL_Cached_Runs_def,
      CL_fueledOpsM_def, CL_FueledM_bind_def, CL_FueledM_pure_def, CL_Except_bind_ok] >>
  rpt (qpat_x_assum ‘?x. _’ strip_assume_tac) >>
  rename1 ‘CL_inferTypeCore _ _ env f 0 cv.type = CL_Except_ok ty’ >>
  rename1 ‘CL_ensureSortCore _ _ env g 0 ty = CL_Except_ok u’ >>
  qexists_tac ‘MAX f g’ >> qexists_tac ‘ty’ >> conj_tac
  >- metis_tac [CL_inferTypeCore_mono, arithmeticTheory.MAX_LE, arithmeticTheory.LESS_EQ_REFL] >>
  qexists_tac ‘u’ >>
  metis_tac [CL_ensureSortCore_mono, arithmeticTheory.MAX_LE, arithmeticTheory.LESS_EQ_REFL]
QED
