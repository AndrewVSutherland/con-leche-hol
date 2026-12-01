Theory CL3_Verify_Cached_NestPosC_18
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Level CLT_Kernel_Expr CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Core
  CLT3_Cached_CheckerC CLT_Kernel_Env CL_Kernel_ExprOps_1 CLT3_Kernel_CheckerBase CLT_Verify_EnvWF
  CLT_Verify_Shift CLT3_Cached_StateC CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2
  CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6
  CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10
  CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14
  CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18
  CL3_Verify_BridgeDecl_19 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3
  CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7
  CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimCS_1 CL3_Kernel_Inductives_SumInstall_1
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_NestPosC_1 CL3_Verify_Cached_NestPosC_2
  CL3_Verify_Cached_NestPosC_3 CL3_Verify_Cached_NestPosC_4 CL3_Verify_Cached_NestPosC_5
  CL3_Verify_Cached_NestPosC_6 CL3_Verify_Cached_NestPosC_7 CL3_Verify_Cached_NestPosC_8
  CL3_Verify_Cached_NestPosC_9 CL3_Verify_Cached_NestPosC_10 CL3_Verify_Cached_NestPosC_11
  CL3_Verify_Cached_NestPosC_12 CL3_Verify_Cached_NestPosC_13 CL3_Verify_Cached_NestPosC_14
  CL3_Verify_Cached_NestPosC_15 CL3_Verify_Cached_NestPosC_16 CL3_Verify_Cached_NestPosC_17 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem field_infer_ok[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e)
Proof
  simp [CL_FueledM_ok_def, CL_fueledOpsM_def] >>
  metis_tac [CL_inferTypeCore_mono]
QED

Theorem field_sort_ok[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).ensureSort env d e)
Proof
  simp [CL_FueledM_ok_def, CL_fueledOpsM_def] >>
  metis_tac [CL_ensureSortCore_mono]
QED

Theorem field_unwrap_ok[local]:
  CL_FueledM_ok (CL_unwrapOr_FueledM opt err)
Proof
  Cases_on `opt` >> simp [CL_unwrapOr_FueledM_def, CL_FueledM_ok_pure,
                          CL_FueledM_ok_throw]
QED

Theorem field_lift_ok[local]:
  CL_FueledM_ok (CL_liftFueled_FueledM what opt)
Proof
  Cases_on `opt` >> simp [CL_liftFueled_FueledM_def, CL_FueledM_ok_pure,
                          CL_FueledM_ok_throw]
QED

Theorem field_bind_ok_rule[local]:
  CL_FueledM_ok (if b then x else y) <=>
    (b ==> CL_FueledM_ok x) /\ (~b ==> CL_FueledM_ok y)
Proof
  Cases_on `b` >> simp []
QED

Theorem field_walk_ok[local]:
  !j. CL_FueledM_ok (CL_checkStructFieldSortsI_FueledM (CL_fueledOpsM mode)
                       env isProp large s nP fvs idxArgs j)
Proof
  Cases_on `isProp` >> Cases_on `large` >> Induct >>
  simp [Once CL_checkStructFieldSortsI_FueledM_def, CL_FueledM_ok_pure] >>
  rpt (irule CL_FueledM_ok_bind >>
       simp [field_unwrap_ok, field_infer_ok, field_sort_ok, field_lift_ok,
             CL_FueledM_ok_throw] >> rpt gen_tac) >>
  simp [field_bind_ok_rule] >> rpt strip_tac >>
  irule CL_FueledM_ok_bind >> simp [CL_FueledM_ok_throw]
QED

Theorem field_larger_run[local]:
  CL_FueledM_ok m /\ CL_Cached_Runs m v ==> ?f. !g. f <= g ==> m g = CL_Except_ok v
Proof
  simp [CL_FueledM_ok_def, CL_Cached_Runs_def] >> metis_tac []
QED

Theorem field_walk_runs_step[local]:
  oEL j fvs = SOME fv /\
  CL_Cached_Runs ((CL_fueledOpsM mode).inferType env (nP + j) (CL_Expr_fvarTypeD fv)) ty /\
  CL_Cached_Runs ((CL_fueledOpsM mode).ensureSort env (nP + j) ty) u /\
  (if isProp then ~large \/ CL_Level_isEquiv u CL_Level_zero = SOME T \/ MEM fv idxArgs
   else CL_Level_leq u s = SOME T) /\
  CL_Cached_Runs
    (CL_checkStructFieldSortsI_FueledM (CL_fueledOpsM mode) env isProp large s nP fvs idxArgs j) v ==>
  CL_Cached_Runs
    (CL_checkStructFieldSortsI_FueledM (CL_fueledOpsM mode) env isProp large s nP fvs idxArgs (SUC j)) v
Proof
  strip_tac >>
  `?a. !f. a <= f ==>
       (CL_fueledOpsM mode).inferType env (nP + j) (CL_Expr_fvarTypeD fv) f = CL_Except_ok ty`
    by (irule field_larger_run >> simp [field_infer_ok]) >>
  `?b. !f. b <= f ==> (CL_fueledOpsM mode).ensureSort env (nP + j) ty f = CL_Except_ok u`
    by (irule field_larger_run >> simp [field_sort_ok]) >>
  `?c. !f. c <= f ==>
       CL_checkStructFieldSortsI_FueledM (CL_fueledOpsM mode) env isProp large s nP fvs idxArgs j f =
       CL_Except_ok v`
    by (irule field_larger_run >> simp [field_walk_ok]) >>
  simp [CL_Cached_Runs_def] >> qexists_tac `a + b + c` >>
  `a <= a + b + c /\ b <= a + b + c /\ c <= a + b + c` by decide_tac >>
  simp [Once CL_checkStructFieldSortsI_FueledM_def, CL_unwrapOr_FueledM_def,
        CL_FueledM_bind_def, CL_FueledM_pure_def, CL_Except_bind_simps] >>
  Cases_on `isProp` >> gvs [CL_liftFueled_FueledM_def, CL_FueledM_pure_def, CL_Except_bind_simps] >>
  Cases_on `large` >> gvs []
QED

(* Lean: ConLeche.Cached.checkStructFieldSortsIS_spec  Verify_Cached_NestPosC.lean:557 *)
Theorem CL_Cached_checkStructFieldSortsIS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(isProp:bool) (large:bool) (s:CL_Level) (nP:num) (fvs:CL_Expr list) (idxArgs:CL_Expr list).
       CL_Cached_FvsWS nP fvs ==>
       (!(j:num) (s0:CL_Cached_CState).
          CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
          CL_Triple_CheckCM
            (CL_checkStructFieldSortsI_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
               env
               isProp
               large
               s
               nP
               fvs
               idxArgs
               j)
            (\(s1:CL_Cached_CState). s1 = s0)
            (\(v:unit) (s':CL_Cached_CState).
               CL_Cached_CSOK CL_CheckMode_verified F env s' /\
               CL_Cached_Runs
                 (CL_checkStructFieldSortsI_FueledM (CL_fueledOpsM CL_CheckMode_verified) env isProp large s
                    nP
                    fvs
                    idxArgs
                    j)
                 v)))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  Induct_on `j` >-
    (simp [CL_Triple_CheckCM_run, Once CL_checkStructFieldSortsI_CheckCM_def,
           CL_StateT_pure_apply, Once CL_checkStructFieldSortsI_FueledM_def,
           CL_Cached_Runs_pure]) >>
  simp [CL_Triple_CheckCM_run, Once CL_checkStructFieldSortsI_CheckCM_def,
        CL_StateT_bind_ok] >>
  Cases_on `oEL j fvs` >>
  simp [CL_unwrapOr_def, CL_StateT_pure_apply, CL_StateT_throw_apply] >>
  rpt (gen_tac ORELSE DISCH_THEN STRIP_ASSUME_TAC) >>
  rename1 `oEL j fvs = SOME fv` >>
  rename1 `(CL_Cached_sharedOpsC _ _).inferType _ _ _ s0 = CL_Except_ok (ty,st1)` >>
  rename1 `(CL_Cached_sharedOpsC _ _).ensureSort _ _ _ st1 = CL_Except_ok (u,st2)` >>
  `CL_Expr_WScoped (j + nP) (CL_Expr_fvarTypeD fv)`
    by (ONCE_REWRITE_TAC [ADD_COMM] >> metis_tac [CL_Cached_FvsWS_get]) >>
  qpat_x_assum `CL_EnvWF env` (fn h =>
    assume_tac h >>
    mp_tac (Q.SPECL [`j + nP`, `CL_Expr_fvarTypeD fv`, `s0`]
              (MATCH_MP CL_Cached_inferS_spec h))) >>
  simp [CL_Triple_CheckCM_run] >> strip_tac >>
  qpat_x_assum `CL_EnvWF env` (fn h =>
    mp_tac (Q.SPECL [`j + nP`, `ty`, `st1`]
              (MATCH_MP CL_Cached_sortS_spec h))) >>
  simp [CL_Triple_CheckCM_run] >> strip_tac >>
  `(if isProp then ~large \/ CL_Level_isEquiv u CL_Level_zero = SOME T \/ MEM fv idxArgs
    else CL_Level_leq u s = SOME T) /\
   CL_checkStructFieldSortsI_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
     env isProp large s nP fvs idxArgs j st2 = CL_Except_ok ((),s')`
    by (Cases_on `isProp` >> fs [CL_StateT_if_apply, CL_StateT_bind_ok, CL_StateT_throw_apply] >-
         (Cases_on `large` >> fs [] >>
          Cases_on `CL_Level_isEquiv u CL_Level_zero = SOME T \/ MEM fv idxArgs` >>
          fs [CL_StateT_bind_ok, CL_StateT_throw_apply]) >>
        Cases_on `CL_Level_leq u s` >>
        fs [CL_liftFueled_def, CL_StateT_pure_apply, CL_StateT_throw_apply] >>
        Cases_on `r:bool` >> gvs [CL_StateT_bind_ok, CL_StateT_throw_apply]) >>
  qpat_x_assum `!s0. _` (mp_tac o Q.SPEC `st2`) >>
  simp [CL_Triple_CheckCM_run] >> strip_tac >>
  simp [] >> irule field_walk_runs_step >> simp [] >>
  qexistsl_tac [`ty`, `u`] >> simp []
QED
