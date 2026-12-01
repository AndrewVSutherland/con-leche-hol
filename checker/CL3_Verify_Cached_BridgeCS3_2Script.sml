Theory CL3_Verify_Cached_BridgeCS3_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Expr
  CLT_Verify_Shift CLT3_Cached_CheckerC CLT3_Cached_StateC CLT3_Kernel_Env CLT3_Kernel_FEnv
  CLT3_Kernel_Inductives_SumInstall CLT_Kernel_Env CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Verify_EnvWF
  CL_T3Triple CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CLT3_Kernel_Error CL_Kernel_ExprOps_1
  CLT3_Kernel_CheckerBase CLT3_Kernel_Inductives_StructParts CL_Kernel_Expr_2
  CL3_Kernel_Inductives_StructInstall_1 CL3_Kernel_Inductives_SumInstall_1 CL3_Verify_BridgeDecl_1
  CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5
  CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9
  CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13
  CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17
  CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_Cached_SimCS_1 CL3_Verify_Cached_BridgeCS1_1 CL3_Verify_Cached_BridgeCS1_2
  CL3_Verify_Cached_BridgeCS1_3 CL3_Verify_Cached_BridgeCS1_4 CL3_Verify_Cached_BridgeCS1_5
  CL3_Verify_Cached_BridgeCS1_6 CL3_Verify_Cached_BridgeCS1_7 CL3_Verify_Cached_NestPosC_1
  CL3_Verify_Cached_NestPosC_2 CL3_Verify_Cached_NestPosC_3 CL3_Verify_Cached_NestPosC_4
  CL3_Verify_Cached_NestPosC_5 CL3_Verify_Cached_NestPosC_6 CL3_Verify_Cached_NestPosC_7
  CL3_Verify_Cached_NestPosC_8 CL3_Verify_Cached_NestPosC_9 CL3_Verify_Cached_NestPosC_10
  CL3_Verify_Cached_NestPosC_11 CL3_Verify_Cached_NestPosC_12 CL3_Verify_Cached_NestPosC_13
  CL3_Verify_Cached_NestPosC_14 CL3_Verify_Cached_NestPosC_15 CL3_Verify_Cached_NestPosC_16
  CL3_Verify_Cached_NestPosC_17 CL3_Verify_Cached_NestPosC_18 CL3_Verify_Cached_NestPosC_19
  CL3_Verify_Cached_NestPosC_20 CL3_Verify_Cached_NestPosC_21 CL3_Verify_Cached_NestPosC_22
  CL3_Verify_Cached_NestPosC_23 CL3_Verify_Cached_NestPosC_24 CL3_Verify_Cached_NestPosC_25
  CL3_Verify_Cached_NestPosC_26 CL3_Kernel_CheckerBase_1 CL3_Verify_Cached_BridgeCS3_1 CL3_Verify_Mono_3 CL_Verify_Denote_IndFrame_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem bridge3_unwrap_ok[local]:
  CL_unwrapOr o0 err s = CL_Except_ok (a,s1) <=> o0 = SOME a /\ s1 = s
Proof
  Cases_on `o0` >> simp [CL_unwrapOr_def, CL_StateT_pure_apply, CL_StateT_throw_apply] >> metis_tac []
QED

Theorem bridge3_unwrap_fuel_ok[local]:
  CL_FueledM_ok (CL_unwrapOr_FueledM o0 err)
Proof
  Cases_on `o0` >> simp [CL_unwrapOr_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem bridge3_defeq_fuel_ok[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d a b)
Proof
  simp [CL_FueledM_ok_def, CL_fueledOpsM_def] >> metis_tac [CL_isDefEqCore_mono]
QED

Theorem bridge3_fuel_pure_bind[local]:
  CL_FueledM_bind (CL_FueledM_pure a) f = f a
Proof
  simp [FUN_EQ_THM, CL_FueledM_bind_def, CL_FueledM_pure_def, CL_Except_bind_def]
QED

Theorem bridge3_fuel_throw_bind[local]:
  CL_FueledM_bind (CL_FueledM_throw e) f = CL_FueledM_throw e
Proof
  simp [FUN_EQ_THM, CL_FueledM_bind_def, CL_FueledM_throw_def, CL_Except_bind_def]
QED

Theorem bridge3_fuel_if_ok[local]:
  CL_FueledM_ok (if b then x else y) <=>
    (b ==> CL_FueledM_ok x) /\ (~b ==> CL_FueledM_ok y)
Proof
  Cases_on `b` >> simp []
QED

Theorem bridge3_doms_fuel_ok[local]:
  !j. CL_FueledM_ok (CL_checkStructDomsAt_FueledM (CL_fueledOpsM mode) env off fvs doms j)
Proof
  Induct >> simp [CL_checkStructDomsAt_FueledM_def, CL_FueledM_ok_pure] >>
  rpt (irule CL_FueledM_ok_bind >>
       simp [bridge3_unwrap_fuel_ok, bridge3_defeq_fuel_ok, LET_THM,
             bridge3_fuel_throw_bind, bridge3_fuel_if_ok, CL_FueledM_ok_throw] >> rpt gen_tac)
QED

Theorem bridge3_runs_bind[local]:
  CL_FueledM_ok x /\ CL_FueledM_ok (f a) /\
  CL_Cached_Runs x a /\ CL_Cached_Runs (f a) b ==>
  CL_Cached_Runs (CL_FueledM_bind x f) b
Proof
  rw [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_Except_bind_ok] >>
  qexists_tac `MAX FF FF'` >> qexists_tac `a` >>
  fs [CL_FueledM_ok_def, MAX_DEF] >> metis_tac [arithmeticTheory.LESS_IMP_LESS_OR_EQ, arithmeticTheory.NOT_LESS]
QED

Theorem bridge3_state_throw_bind[local]:
  CL_StateT_bind (CL_StateT_throw e) f = CL_StateT_throw e
Proof
  simp [FUN_EQ_THM, CL_StateT_bind_apply, CL_StateT_throw_apply]
QED

Theorem bridge3_state_guard_ok[local]:
  (if b then m else CL_StateT_throw e) s = CL_Except_ok r <=>
    b /\ m s = CL_Except_ok r
Proof
  Cases_on `b` >> simp [CL_StateT_throw_apply]
QED

(* The frozen T3 and T2 selectors are definitionally the same operation. *)
Theorem bridge3_fvarTypeD_eq[local]:
  CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD = CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD
Proof
  simp [FUN_EQ_THM] >> Cases >>
  simp [CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def,
        CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def]
QED

fun bridge3_run th = SIMP_RULE (srw_ss ()) [CL_Triple_CheckCM_run, bridge3_fvarTypeD_eq] th;

(* Lean: ConLeche.Cached.checkStructDomsAtS_spec  Verify_Cached_BridgeCS3.lean:84 *)
Theorem CL_Cached_checkStructDomsAtS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(off:num) (fvs:CL_Expr list) (doms:CL_Expr list).
       (!(i:num) (x:CL_Expr). oEL i fvs = SOME x ==> CL_Expr_WScoped (off + i) (CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD x)) ==>
       (!(i:num) (x:CL_Expr). oEL i doms = SOME x ==> CL_Expr_WScoped (off + i) x) ==>
       (!(j:num) (s0:CL_Cached_CState).
          CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
          CL_Triple_CheckCM
            (CL_checkStructDomsAt_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env
               off
               fvs
               doms
               j)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:unit) (s':CL_Cached_CState).
               CL_Cached_CSOK CL_CheckMode_verified F env s' /\
               CL_Cached_Runs
                 (CL_checkStructDomsAt_FueledM (CL_fueledOpsM CL_CheckMode_verified) env off fvs doms j)
                 v)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  Induct_on `j` >-
    simp [CL_Triple_CheckCM_run, CL_checkStructDomsAt_CheckCM_def,
          CL_checkStructDomsAt_FueledM_def, CL_StateT_pure_apply, CL_Cached_Runs_pure] >>
  simp [CL_Triple_CheckCM_run, CL_checkStructDomsAt_CheckCM_def, CL_StateT_bind_ok,
        bridge3_unwrap_ok, LET_THM] >> rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  Cases_on `r:bool` >> gvs [CL_StateT_bind_ok, CL_StateT_throw_apply, bridge3_fvarTypeD_eq] >>
  `CL_Expr_WScoped (j + off) (CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD a) /\ CL_Expr_WScoped (j + off) b` by metis_tac [] >>
  drule_all (bridge3_run CL_Cached_defeqS_spec) >> strip_tac >>
  qpat_x_assum `!s. _ ==> CL_Triple_CheckCM _ _ _` (drule_all o bridge3_run) >> strip_tac >>
  simp [CL_checkStructDomsAt_FueledM_def, CL_unwrapOr_FueledM_def, bridge3_fvarTypeD_eq,
        bridge3_fuel_pure_bind, LET_THM, ADD_COMM] >>
  irule bridge3_runs_bind >> simp [bridge3_defeq_fuel_ok] >> qexists_tac `T` >>
  simp [bridge3_defeq_fuel_ok, bridge3_doms_fuel_ok, ADD_COMM]
QED

(* Lean: ConLeche.Cached.checkSumTeleS_spec  Verify_Cached_BridgeCS3.lean:103 *)
Theorem CL_Cached_checkSumTeleS_spec:
  !(env:CL_Env) (s0:CL_Cached_CState) (n:num) (cvTa0:CL_ConstantVal).
    CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
    CL_Expr_WScoped 0 cvTa0.type ==>
    CL_Triple_CheckCM (CL_checkSumTele n cvTa0) (\(s:CL_Cached_CState). s = s0)
      (\(v:CL_ConstantVal # CL_Level) (s':CL_Cached_CState).
         CL_Cached_CSOK CL_CheckMode_verified F env s' /\
         CL_Cached_Runs (CL_checkSumTele_FueledM n cvTa0) v /\
         CL_Expr_WScoped 0 (FST v).type)
Proof
  rw [CL_Triple_CheckCM_run, CL_checkSumTele_def, CL_checkSumTele_FueledM_def] >>
  Cases_on `CL_Expr_stripPis n cvTa0.type` >>
  gvs [CL_StateT_pure_apply, CL_StateT_throw_apply] >>
  PairCases_on `x` >> Cases_on `x1` >>
  gvs [CL_StateT_pure_apply, CL_StateT_throw_apply, CL_Cached_Runs_pure]
QED

Theorem bridge3_infer_fuel_ok[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e)
Proof
  simp [CL_FueledM_ok_def, CL_fueledOpsM_def] >> metis_tac [CL_inferTypeCore_mono]
QED

Theorem bridge3_sort_fuel_ok[local]:
  CL_FueledM_ok ((CL_fueledOpsM mode).ensureSort env d e)
Proof
  simp [CL_FueledM_ok_def, CL_fueledOpsM_def] >> metis_tac [CL_ensureSortCore_mono]
QED

Theorem bridge3_lift_fuel_ok[local]:
  CL_FueledM_ok (CL_liftFueled_FueledM what o0)
Proof
  Cases_on `o0` >> simp [CL_liftFueled_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

fun bridge3_fuel_tac more =
  let val rules = more @ [LET_THM, bridge3_fuel_throw_bind, bridge3_fuel_if_ok,
         bridge3_unwrap_fuel_ok, bridge3_infer_fuel_ok, bridge3_sort_fuel_ok,
         bridge3_lift_fuel_ok, CL_FueledM_ok_throw, CL_FueledM_ok_pure]
  in simp rules >> rpt (strip_tac ORELSE (irule CL_FueledM_ok_bind >> simp rules)) end;

Theorem bridge3_const_fuel_ok[local]:
  CL_FueledM_ok (CL_checkConstantVal_FueledM (CL_fueledOpsM mode) env cv a b c)
Proof
  bridge3_fuel_tac [CL_checkConstantVal_FueledM_def]
QED

Theorem bridge3_fields_fuel_ok[local]:
  !j. CL_FueledM_ok (CL_checkStructFieldSortsI_FueledM (CL_fueledOpsM mode) env isProp large u nP fvs idxArgs j)
Proof
  Induct >> bridge3_fuel_tac [CL_checkStructFieldSortsI_FueledM_def] >> fs []
QED

Theorem bridge3_ctor_fuel_ok[local]:
  CL_FueledM_ok (CL_checkSumCtor_FueledM (CL_fueledOpsM mode) env0 env TT lps nP nIdx resSort isProp large cvC nF cvTa)
Proof
  simp [CL_checkSumCtor_FueledM_def, LET_THM] >>
  irule CL_FueledM_ok_bind >> simp [bridge3_const_fuel_ok] >>
  irule CL_FueledM_ok_bind >> simp [bridge3_unwrap_fuel_ok] >>
  Cases >> bridge3_fuel_tac [bridge3_doms_fuel_ok, bridge3_fields_fuel_ok]
QED

Theorem bridge3_ctors_fuel_ok[local]:
  !cs. CL_FueledM_ok (CL_checkSumCtors_FueledM (CL_fueledOpsM mode) env0 env TT lps nP nIdx resSort isProp large cvTa cs)
Proof
  Induct >> simp [CL_checkSumCtors_FueledM_def, CL_FueledM_ok_pure] >>
  gen_tac >> irule CL_FueledM_ok_bind >> simp [bridge3_ctor_fuel_ok]
QED

Theorem bridge3_oEL_map[local]:
  !i xs. oEL i (MAP f xs) = OPTION_MAP f (oEL i xs)
Proof
  Induct >> Cases_on `xs` >> simp [oEL_def]
QED

Theorem bridge3_wscoped_map[local]:
  CL_Cached_FvsWS off fvs /\ oEL i (MAP CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD fvs) = SOME x ==>
  CL_Expr_WScoped (off + i) x
Proof
  Cases_on `oEL i fvs` >> simp [bridge3_oEL_map, CL_Cached_FvsWS_def, bridge3_fvarTypeD_eq] >> metis_tac []
QED

(* Lean: ConLeche.Cached.checkSumCtorS_spec  Verify_Cached_BridgeCS3.lean:112 *)
Theorem CL_Cached_checkSumCtorS_spec:
  !(env:CL_Env) (s0:CL_Cached_CState).
    CL_EnvWF env ==>
    (!(env0:CL_Env) (TT:CL_Name) (lps:CL_Name list) (nP:num) (nIdx:num) (resSort:CL_Level) (isProp:bool) (large:bool) (cvC:CL_ConstantVal) (nF:num) (cvTa:CL_ConstantVal).
       ~CL_Expr_hasFvar cvTa.type ==>
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_checkSumCtor_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env0 env TT
            lps
            nP
            nIdx
            resSort
            isProp
            large
            cvC
            nF
            cvTa)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs
              (CL_checkSumCtor_FueledM (CL_fueledOpsM CL_CheckMode_verified) env0 env TT lps nP nIdx resSort
                 isProp
                 large
                 cvC
                 nF
                 cvTa)
              v))
Proof
  simp [CL_Triple_CheckCM_run, CL_checkSumCtor_CheckCM_def, CL_StateT_bind_ok,
        bridge3_unwrap_ok, LET_THM] >> rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  rename1 `CL_Expr_stripPis _ cvC.type = SOME tele` >> PairCases_on `tele` >>
  gvs [LET_THM, bridge3_state_throw_bind, bridge3_state_guard_ok, CL_StateT_bind_ok,
       bridge3_unwrap_ok, bridge3_fvarTypeD_eq] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  drule_all (bridge3_run CL_Cached_checkConstantValS_spec) >> strip_tac >>
  `CL_Expr_WScoped 0 cvTa.type` by metis_tac [CL_Cached_wscoped_of_hasFvar_false] >>
  rename1 `CL_openPisAtFvars nP cvC.type 0 = SOME cq` >>
  rename1 `CL_openPisAtFvars nP cvTa.type 0 = SOME tq` >>
  rename1 `CL_openPisAtFvars nF (SND cq) nP = SOME xq` >>
  PairCases_on `cq` >> PairCases_on `tq` >> PairCases_on `xq` >> fs [] >>
  `CL_Cached_FvsWS 0 cq0 /\ CL_Cached_FvsWS 0 tq0` by metis_tac [CL_Cached_fvsWS_openPis] >>
  `CL_Cached_FvsWS nP xq0` by
    metis_tac [CL_Cached_fvsWS_openPis, CL_openPisAtFvars_WScoped, ADD_CLAUSES] >>
  `!i x. oEL i (MAP CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD tq0) = SOME x ==> CL_Expr_WScoped i x` by
    metis_tac [bridge3_wscoped_map, ADD_CLAUSES] >>
  qpat_x_assum `CL_Cached_FvsWS 0 cq0`
    (assume_tac o SIMP_RULE (srw_ss ()) [CL_Cached_FvsWS_def, bridge3_fvarTypeD_eq]) >>
  drule_then (qspecl_then [`0`, `cq0`, `MAP CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD tq0`] mp_tac)
    (bridge3_run CL_Cached_checkStructDomsAtS_spec) >> simp [] >>
  disch_then (qspecl_then [`nP`, `s1`, `s1'`] mp_tac) >> impl_tac >- simp [] >> strip_tac >>
  drule_all (bridge3_run CL_Cached_checkStructFieldSortsIS_spec) >> strip_tac >>
  simp [CL_checkSumCtor_FueledM_def, CL_unwrapOr_FueledM_def, bridge3_fvarTypeD_eq,
        bridge3_fuel_pure_bind, LET_THM, ADD_COMM] >>
  irule bridge3_runs_bind >> simp [bridge3_const_fuel_ok] >> conj_tac >-
    bridge3_fuel_tac [bridge3_fields_fuel_ok, bridge3_doms_fuel_ok] >>
  irule bridge3_runs_bind >>
  simp [bridge3_fields_fuel_ok, bridge3_doms_fuel_ok]
QED

(* Lean: ConLeche.Cached.checkSumCtorsS_spec  Verify_Cached_BridgeCS3.lean:130 *)
Theorem CL_Cached_checkSumCtorsS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(env0:CL_Env) (TT:CL_Name) (lps:CL_Name list) (nP:num) (nIdx:num) (resSort:CL_Level) (isProp:bool) (large:bool) (cvTa:CL_ConstantVal).
       ~CL_Expr_hasFvar cvTa.type ==>
       (!(cs:(CL_ConstantVal # num) list) (s0:CL_Cached_CState).
          CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
          CL_Triple_CheckCM
            (CL_checkSumCtors_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env0 env
               TT
               lps
               nP
               nIdx
               resSort
               isProp
               large
               cvTa
               cs)
            (\(s:CL_Cached_CState). s = s0)
            (\(v:unit) (s':CL_Cached_CState).
               CL_Cached_CSOK CL_CheckMode_verified F env s' /\
               CL_Cached_Runs
                 (CL_checkSumCtors_FueledM (CL_fueledOpsM CL_CheckMode_verified) env0 env TT lps nP nIdx
                    resSort
                    isProp
                    large
                    cvTa
                    cs)
                 v)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Induct_on `cs` >-
    simp [CL_Triple_CheckCM_run, CL_checkSumCtors_CheckCM_def, CL_StateT_pure_apply,
          CL_checkSumCtors_FueledM_def, CL_Cached_Runs_pure] >>
  fs [CL_Triple_CheckCM_run, CL_checkSumCtors_CheckCM_def, CL_StateT_bind_ok] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  drule_all (bridge3_run CL_Cached_checkSumCtorS_spec) >> strip_tac >>
  first_x_assum (drule_then drule) >> strip_tac >>
  simp [CL_checkSumCtors_FueledM_def] >>
  irule bridge3_runs_bind >>
  simp [bridge3_ctor_fuel_ok, bridge3_ctors_fuel_ok]
QED
