Theory CL3_Verify_Cached_GenRecC_16
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Cached_CheckerC CLT_Kernel_Env
  CLT3_Kernel_CheckerBase CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Cached_StateC CLT3_Kernel_Level
  CLT3_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Level
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck
  CLT3_Kernel_Inductives_BlockShape CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2
  CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6
  CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10
  CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14
  CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18
  CL3_Verify_BridgeDecl_19 CL3_Verify_Cached_SimCS_1 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
  CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_DeclCheck_1 CL3_Verify_Cached_GenRecC_1
  CL3_Verify_Cached_GenRecC_2 CL3_Verify_Cached_GenRecC_3 CL3_Verify_Cached_GenRecC_4
  CL3_Verify_Cached_GenRecC_5 CL3_Verify_Cached_GenRecC_6 CL3_Verify_Cached_GenRecC_7
  CL3_Verify_Cached_GenRecC_8 CL3_Verify_Cached_GenRecC_9 CL3_Verify_Cached_GenRecC_10
  CL3_Verify_Cached_GenRecC_11 CL3_Verify_Cached_GenRecC_12 CL3_Verify_Cached_GenRecC_13
  CL3_Verify_Cached_GenRecC_14 CL3_Verify_Cached_GenRecC_15
  CL3_Verify_CheckerF_1 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.inferS_specF  Verify_Cached_GenRecC.lean:512 *)
Theorem CL_Cached_inferS_specF:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(d:num) (e:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Expr_WScoped d e ==>
       CL_Triple_CheckCM
         ((CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)).inferType (CL_mkFEnv env).env d e)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).inferType (CL_mkFEnv env).env d e) v /\
            CL_Expr_WScoped d v))
Proof
  simp [CL_mkFEnv_env, CL_Cached_inferS_spec]
QED

(* Lean: ConLeche.Cached.sortS_specF  Verify_Cached_GenRecC.lean:521 *)
Theorem CL_Cached_sortS_specF:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(d:num) (e:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Expr_WScoped d e ==>
       CL_Triple_CheckCM
         ((CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)).ensureSort (CL_mkFEnv env).env d e)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Level) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).ensureSort (CL_mkFEnv env).env d e) v))
Proof
  simp [CL_mkFEnv_env, CL_Cached_sortS_spec]
QED

Theorem genRec_fueled_ops_ok[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e) /\
  CL_FueledM_ok ((CL_fueledOpsM mode).ensureSort env d e) /\
  CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d a b)
Proof
  simp [CL_FueledM_ok_def, CL_fueledOpsM_def] >>
  metis_tac [CL_inferTypeCore_mono, CL_ensureSortCore_mono, CL_isDefEqCore_mono]
QED

val genRec_run = SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run];
val genRec_state = [CL_StateT_if_apply, CL_StateT_bind_ok,
                    CL_StateT_throw_apply, CL_StateT_pure_apply];
val genRec_guards =
  rpt (qpat_x_assum `(if _ then _ else _) = CL_Except_ok _` mp_tac >>
       IF_CASES_TAC >> simp genRec_state >> strip_tac);

(* Lean: ConLeche.Cached.classConstOkS_spec  Verify_Cached_GenRecC.lean:529 *)
Theorem CL_Cached_classConstOkS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(cv:CL_ConstantVal) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_classConstOk_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
            (CL_mkFEnv env)
            cv)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs
              (CL_classConstOk_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env) cv)
              v /\
            CL_Cached_TyClosed cv))
Proof
  rw [CL_Triple_CheckCM_run] >>
  fs (CL_classConstOk_CheckCM_def :: genRec_state) >> genRec_guards >>
  gvs [] >>
  `CL_Expr_WScoped 0 cv.type` by
    metis_tac [CL_Cached_tyClosed_of_not_hasFvar, CL_Cached_TyClosed_def] >>
  drule_all (genRec_run CL_Cached_inferS_specF) >> strip_tac >>
  drule_all (genRec_run CL_Cached_sortS_specF) >> strip_tac >>
  simp [CL_classConstOk_FueledM_def, CL_Cached_TyClosed_def] >>
  irule CL_Cached_Runs_bind >>
  simp [CL_FueledM_ok_bind, genRec_fueled_ops_ok, CL_FueledM_ok_pure] >>
  qexists_tac `stype` >> simp [] >>
  irule CL_Cached_Runs_bind >>
  simp [genRec_fueled_ops_ok, CL_FueledM_ok_pure, CL_Cached_Runs_pure] >>
  qexists_tac `xu` >> simp []
QED

(* Lean: ConLeche.Cached.defeqS_specF  Verify_Cached_GenRecC.lean:540 *)
Theorem CL_Cached_defeqS_specF:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM
         ((CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)).isDefEq (CL_mkFEnv env).env d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs ((CL_fueledOpsM CL_CheckMode_verified).isDefEq (CL_mkFEnv env).env d a b) v))
Proof
  simp [CL_mkFEnv_env, CL_Cached_defeqS_spec]
QED

Theorem genRec_fueled_throw_bind[local]:
  CL_FueledM_bind (CL_FueledM_throw e) f = CL_FueledM_throw e
Proof
  simp [FUN_EQ_THM, CL_FueledM_bind_def, CL_FueledM_throw_def,
        CL_Except_bind_simps]
QED

Theorem genRec_fueled_if_ok[local]:
  CL_FueledM_ok (if b then x else y) <=>
  if b then CL_FueledM_ok x else CL_FueledM_ok y
Proof
  Cases_on `b` >> simp []
QED

Theorem genRec_fueled_infer_sort_ok[local]:
  CL_FueledM_ok
    (CL_FueledM_bind ((CL_fueledOpsM mode).inferType env 0 ty)
       (\stype. CL_FueledM_bind ((CL_fueledOpsM mode).ensureSort env 0 stype)
                   (\u. CL_FueledM_pure ())))
Proof
  simp [CL_FueledM_ok_def, CL_FueledM_bind_def, CL_Except_bind_ok,
        CL_FueledM_pure_def, CL_fueledOpsM_def] >>
  metis_tac [CL_inferTypeCore_mono, CL_ensureSortCore_mono]
QED

Theorem genRec_const_ok_mono[local]:
  CL_FueledM_ok (CL_classConstOk_FueledM (CL_fueledOpsM mode) fe cv)
Proof
  simp [CL_classConstOk_FueledM_def, genRec_fueled_throw_bind,
        genRec_fueled_if_ok, CL_FueledM_ok_throw, genRec_fueled_infer_sort_ok]
QED

(* Lean: ConLeche.Cached.classRecTyCheckS_spec  Verify_Cached_GenRecC.lean:548 *)
Theorem CL_Cached_classRecTyCheckS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(cvRi:CL_ConstantVal) (cvG:CL_ConstantVal).
       CL_Cached_TyClosed cvRi ==>
       (!(s0:CL_Cached_CState).
          CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
          CL_Triple_CheckCM
            (CL_classRecTyCheck_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
               (CL_mkFEnv env)
               cvRi
               cvG)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:unit) (s':CL_Cached_CState).
               CL_Cached_CSOK CL_CheckMode_verified F env s' /\
               CL_Cached_Runs
                 (CL_classRecTyCheck_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env) cvRi cvG)
                 v /\
               CL_Cached_TyClosed cvG)))
Proof
  rw [CL_Triple_CheckCM_run] >>
  gvs (CL_classRecTyCheck_CheckCM_def :: genRec_state) >>
  genRec_guards >> gvs [] >>
  drule_all (genRec_run CL_Cached_classConstOkS_spec) >> strip_tac >>
  gvs [CL_Cached_TyClosed_def] >>
  drule_all (genRec_run CL_Cached_defeqS_specF) >> strip_tac >>
  simp [CL_classRecTyCheck_FueledM_def] >>
  irule CL_Cached_Runs_bind >>
  simp [genRec_const_ok_mono, CL_FueledM_ok_bind, genRec_fueled_ops_ok,
        CL_FueledM_ok_pure, CL_FueledM_ok_throw, genRec_fueled_if_ok] >>
  TRY (qexists_tac `()` >> simp []) >>
  irule CL_Cached_Runs_bind >>
  simp [genRec_fueled_ops_ok, CL_FueledM_ok_pure, CL_FueledM_ok_throw, genRec_fueled_if_ok] >>
  qexists_tac `T` >> simp [CL_Cached_Runs_pure]
QED

(* Lean: ConLeche.Cached.classRecTyOkS_spec  Verify_Cached_GenRecC.lean:558 *)
Theorem CL_Cached_classRecTyOkS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(g:CL_ClassGen) (k:num) (rc:CL_RecShape) (cvRi:CL_ConstantVal) (c:num).
       CL_Cached_TyClosed cvRi ==>
       (!(s0:CL_Cached_CState).
          CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
          CL_Triple_CheckCM
            (CL_classRecTyOk_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
               (CL_mkFEnv env)
               g
               k
               rc
               cvRi
               c)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:CL_ConstantVal) (s':CL_Cached_CState).
               CL_Cached_CSOK CL_CheckMode_verified F env s' /\
               CL_Cached_Runs
                 (CL_classRecTyOk_FueledM (CL_fueledOpsM CL_CheckMode_verified) (CL_mkFEnv env) g k rc cvRi c)
                 v /\
               CL_Cached_TyClosed v)))
Proof
  rw [CL_Triple_CheckCM_run] >>
  fs (CL_classRecTyOk_CheckCM_def :: genRec_state) >> genRec_guards >>
  Cases_on `CL_classGenRecTy g c` >> gvs (CL_unwrapOr_def :: genRec_state) >>
  drule_all (genRec_run CL_Cached_classRecTyCheckS_spec) >> strip_tac >>
  gvs [CL_classRecTyOk_FueledM_def, CL_unwrapOr_FueledM_def,
       CL_Cached_Runs_def, CL_FueledM_bind_def, CL_FueledM_pure_def,
       CL_Except_bind_simps, CL_Except_bind_ok] >>
  metis_tac []
QED
