Theory CL3_Verify_Cached_BridgeC_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Cached_CheckerC
  CLT_Kernel_Env CLT3_Kernel_CoreDefs CLT_Kernel_ExprOps CLT_Verify_EnvWF CL_Kernel_Name_1 CLT3_Cached_StateC
  CLT3_Kernel_Checker CLT_Kernel_CoreDefs CLT3_Kernel_NatOpPinSet CLT3_Cached_CoreC CLT3_Kernel_Name
  CLT3_Cached_ParsedC CLT3_Cached_IndPass CLT3_Kernel_Core CLT3_Cached_ExprOpsC CLT3_Kernel_CheckerBase
  CLT_Kernel_Level CLT_Verify_Shift CLT3_Kernel_Basis CLT3_Kernel_DeclCheck CLT3_Kernel_TrustAxioms
  CLT3_Kernel_Basis_Names CLT3_Kernel_StdAxioms CLT_Kernel_Basis_Names CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2
  CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6
  CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10
  CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14
  CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18
  CL3_Verify_BridgeDecl_19 CL3_Verify_BridgeWfImp_1 CL3_Verify_Cached_BridgeCS1_1 CL3_Verify_Cached_BridgeCS1_2
  CL3_Verify_Cached_BridgeCS1_3 CL3_Verify_Cached_BridgeCS1_4 CL3_Verify_Cached_BridgeCS1_5
  CL3_Verify_Cached_BridgeCS1_6 CL3_Verify_Cached_BridgeCS1_7 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
  CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Kernel_Checker_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Kernel_CheckerBase_1
  CL3_Kernel_DeclCheck_1 CL3_Verify_CheckerF_1 CL3_Verify_CheckerF_2 CL3_Verify_CheckerF_3
  CL3_Verify_Cached_GuardsC_1 CL3_Verify_Cached_GuardsC_2 CL3_Verify_Cached_GuardsC_3
  CL3_Verify_Cached_GuardsC_4 CL3_Verify_Cached_GuardsC_5 CL3_Verify_Cached_BridgeCSDecl_1
  CL3_Verify_Cached_BridgeCS4_1 CL3_Kernel_StdAxioms_1 CL3_Kernel_CoreDefs_1 CL3_Kernel_TrustAxioms_1
  CL3_Kernel_CheckDecl_1 CL3_Verify_Cached_BridgeC_1 CL3_Verify_Cached_BridgeC_2 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.certifyNatOpEqsS_spec  Verify_Cached_BridgeC.lean:140 *)
Theorem CL_Cached_certifyNatOpEqsS_spec:
  !(env:CL_Env) (s0:CL_Cached_CState).
    CL_EnvWF env ==>
    (!(c:CL_Name) (v:CL_Expr).
       MEM c CL_natOpNames ==>
       ~CL_Expr_hasFvar v ==>
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_certifyNatEqs (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) (CL_mkFEnv env).env
            (MAP
               (\(eq:CL_Expr # CL_Expr).
                  (CL_Expr_substConst0 c v (FST eq), CL_Expr_substConst0 c v (SND eq)))
               (CL_natOpEquations 0 c)))
         (\(s:CL_Cached_CState). s = s0)
         (\(r:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs
              (CL_certifyNatEqs_FueledM (CL_fueledOpsM CL_CheckMode_verified) env
                 (MAP
                    (\(eq:CL_Expr # CL_Expr).
                       (CL_Expr_substConst0 c v (FST eq), CL_Expr_substConst0 c v (SND eq)))
                    (CL_natOpEquations 0 c)))
              r))
Proof
rw [CL_mkFEnv_env] >> irule CL_Cached_certifyNatEqsS_spec >> simp [] >>
  rw [MEM_MAP] >>
  drule_all CL_natOpEquations_wscopedB >>
  simp [] >> metis_tac [CL_wscopedB_substConst0]
QED

(* Lean: ConLeche.Cached.checkDivModPinConsS_spec  Verify_Cached_BridgeC.lean:155 *)
Theorem CL_Cached_checkDivModPinConsS_spec:
  !(pins:CL_NatOpPinSet list) (env:CL_Env) (s0:CL_Cached_CState).
    CL_EnvWF env ==>
    (!(cv:CL_ConstantVal) (value:CL_Expr) (hint:CL_ReducibilityHint) (ci:CL_ConstantInfo).
       ci = CL_ConstantInfo_defnInfo cv value hint ==>
       MEM cv.name CL_natDivModNames ==>
       ~CL_Expr_hasFvar value ==>
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM
         (CL_checkDivModPin_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) pins env
            <| consts := (ci :: env.consts) ; tables := env.tables |>
            cv.name)
         (\(s:CL_Cached_CState). s = s0)
         (\(r:unit) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs
              (CL_checkDivModPin_FueledM (CL_fueledOpsM CL_CheckMode_verified) pins env
                 <| consts := (ci :: env.consts) ; tables := env.tables |>
                 cv.name)
              r))
Proof
rw [] >>
  mp_tac (Q.SPECL [`pins`, `env`, `s0`] CL_Cached_checkDivModPinS_spec) >>
  simp [] >> disch_then (qspecl_then
    [`<|consts := CL_ConstantInfo_defnInfo cv value hint :: env.consts; tables := env.tables|>`, `cv.name`] mp_tac) >>
  mp_tac (Q.SPECL [`CL_ConstantInfo_defnInfo cv value hint`, `env`] CL_Env_findQ_cons_self) >>
  simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def, CL_Triple_CheckCM_run]
QED

(* Successful primitive fueled operations remain successful at larger fuel. *)
Triviality bridge_ops_ok[simp]:
  CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e) /\
  CL_FueledM_ok ((CL_fueledOpsM mode).ensureSort env d e) /\
  CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d a b)
Proof
  simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
  metis_tac [CL_inferTypeCore_mono, CL_ensureSortCore_mono, CL_isDefEqCore_mono]
QED

Triviality bridge_lift_ok[simp]:
  CL_FueledM_ok (CL_liftFueled_FueledM what oo)
Proof
  Cases_on `oo` >> simp [CL_liftFueled_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

(* Only the continuation chosen by the successful first result needs monotonicity. *)
Triviality bridge_runs_bind:
  CL_Cached_Runs x a /\ CL_Cached_Runs (f a) b /\
  CL_FueledM_ok x /\ CL_FueledM_ok (f a) ==>
  CL_Cached_Runs (CL_FueledM_bind x f) b
Proof
  rw [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_Except_bind_ok, CL_FueledM_ok_def] >>
  metis_tac [arithmeticTheory.LESS_EQ_ADD, arithmeticTheory.ADD_COMM]
QED

val bridge_run = SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run];
fun bridge_use th = drule_all_then strip_assume_tac (bridge_run th);
val bridge_next = fs [Once CL_StateT_bind_ok];
val bridge_guard = [CL_StateT_if_apply, CL_StateT_bind_throw, CL_StateT_throw_apply, CL_StateT_pure_apply];
val bridge_vals = [CL_Expr_allLevelParamsDefinedC_spec, CL_Cached_constsResolveFC_spec,
                   CL_constsResolveF_eq, CL_FEnv_ok_mkFEnv];
val bridge_infer = bridge_use CL_Cached_inferK_spec;
val bridge_defeq = bridge_use CL_Cached_defeqK_spec;
Triviality bridge_if_ok:
  (b ==> CL_FueledM_ok x) /\ (~b ==> CL_FueledM_ok y) ==>
  CL_FueledM_ok (if b then x else y)
Proof
  Cases_on `b` >> simp []
QED

Triviality bridge_fueled_throw_bind:
  CL_FueledM_bind (CL_FueledM_throw e) f = CL_FueledM_throw e
Proof
  simp [FUN_EQ_THM, CL_FueledM_bind_def, CL_FueledM_throw_def, CL_Except_bind_def]
QED

val bridge_ok_simp = [CL_FueledM_ok_pure, CL_FueledM_ok_throw, bridge_fueled_throw_bind];
fun bridge_mono defs =
  simp (defs @ bridge_ok_simp) >>
  rpt (FIRST [irule CL_FueledM_ok_bind, irule bridge_if_ok,
              conj_tac, gen_tac, disch_tac, BasicProvers.TOP_CASE_TAC] >> simp bridge_ok_simp);

(* Take the first bind's successful value from its run hypothesis. *)
fun bridge_bind (asl, goal) =
  case strip_comb goal of
    (runs, [m, _]) =>
      (case strip_comb m of
         (_, [x, _]) =>
           let fun witness th =
             case strip_comb (concl th) of
               (h, [p, a]) => if is_const h andalso is_const runs andalso
                                same_const h runs andalso aconv x p
                              then EXISTS_TAC a else NO_TAC
             | _ => NO_TAC
           in (irule bridge_runs_bind >> simp bridge_ok_simp >>
               TRY (first_assum witness) >> simp bridge_ok_simp >>
               TRY (conj_tac >- (bridge_mono [] >> NO_TAC))) (asl, goal)
           end
       | _ => NO_TAC (asl, goal))
  | _ => NO_TAC (asl, goal);

(* Lean: ConLeche.Cached.checkDefnValCI_spec  Verify_Cached_BridgeC.lean:174 *)
Theorem CL_Cached_checkDefnValCI_spec:
  !(env:CL_Env) (s0:CL_Cached_CState).
    CL_EnvWF env ==>
    (!(cv:CL_ConstantVal) (value:CL_Expr) (hint:CL_ReducibilityHint).
       CL_Expr_WScoped 0 cv.type ==>
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM (CL_Cached_checkDefnValCI CL_CheckMode_verified (CL_mkFEnv env) cv value hint)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_ConstantInfo) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs (CL_checkDefnVal_FueledM (CL_fueledOpsM CL_CheckMode_verified) env cv value hint)
              <| consts := (v :: env.consts) ; tables := env.tables |> /\
            v = CL_ConstantInfo_defnInfo cv value hint /\
            ~CL_Expr_hasFvar value))
Proof
  rw [CL_Triple_CheckCM_run, CL_Cached_checkDefnValCI_def] >>
  fs (AllCaseEqs() :: bridge_guard @ bridge_vals) >>
  `CL_Expr_WScoped 0 value` by metis_tac [CL_Cached_wscoped_of_hasFvar_false] >>
  bridge_next >> bridge_infer >>
  bridge_next >>
  gvs (AllCaseEqs() :: bridge_guard) >> bridge_defeq >>
  simp [CL_checkDefnVal_FueledM_def, CL_Cached_Runs_pure_eq] >>
  bridge_bind >>
  bridge_bind >> simp [CL_Cached_Runs_pure_eq]
QED

(* Lean: ConLeche.Cached.checkThmValCI_spec  Verify_Cached_BridgeC.lean:187 *)
Theorem CL_Cached_checkThmValCI_spec:
  !(env:CL_Env) (s0:CL_Cached_CState).
    CL_EnvWF env ==>
    (!(cv:CL_ConstantVal) (value:CL_Expr).
       CL_Expr_WScoped 0 cv.type ==>
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM (CL_Cached_checkThmValCI CL_CheckMode_verified (CL_mkFEnv env) cv value)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_ConstantInfo) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs (CL_checkThmVal_FueledM (CL_fueledOpsM CL_CheckMode_verified) env cv value)
              <| consts := (v :: env.consts) ; tables := env.tables |> /\
            v = CL_ConstantInfo_thmInfo cv))
Proof
  rw [CL_Triple_CheckCM_run, CL_Cached_checkThmValCI_def] >>
  bridge_next >> bridge_infer >>
  bridge_next >> bridge_use CL_Cached_opSIxC_spec >>
  bridge_next >> bridge_use CL_Cached_liftFueled_spec >>
  fs (AllCaseEqs() :: bridge_guard @ bridge_vals) >>
  `CL_Expr_WScoped 0 value` by metis_tac [CL_Cached_wscoped_of_hasFvar_false] >>
  bridge_next >> bridge_infer >>
  bridge_next >>
  gvs (AllCaseEqs() :: bridge_guard) >> bridge_defeq >>
  simp [CL_checkThmVal_FueledM_def, CL_Cached_Runs_pure_eq] >>
  bridge_bind >>
  bridge_bind >>
  bridge_bind >>
  bridge_bind >>
  bridge_bind >> simp [CL_Cached_Runs_pure_eq]
QED

(* Lean: ConLeche.Cached.checkOpaqueValCI_spec  Verify_Cached_BridgeC.lean:201 *)
Theorem CL_Cached_checkOpaqueValCI_spec:
  !(env:CL_Env) (s0:CL_Cached_CState).
    CL_EnvWF env ==>
    (!(cv:CL_ConstantVal) (value:CL_Expr).
       CL_Expr_WScoped 0 cv.type ==>
       CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
       CL_Triple_CheckCM (CL_Cached_checkOpaqueValCI CL_CheckMode_verified (CL_mkFEnv env) cv value)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_ConstantInfo) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs (CL_checkOpaqueVal_FueledM (CL_fueledOpsM CL_CheckMode_verified) env cv value)
              <| consts := (v :: env.consts) ; tables := env.tables |> /\
            v = CL_ConstantInfo_axiomInfo cv /\
            ~CL_Expr_hasFvar value))
Proof
  rw [CL_Triple_CheckCM_run, CL_Cached_checkOpaqueValCI_def] >>
  fs (AllCaseEqs() :: bridge_guard @ bridge_vals) >>
  `CL_Expr_WScoped 0 value` by metis_tac [CL_Cached_wscoped_of_hasFvar_false] >>
  bridge_next >> bridge_infer >>
  bridge_next >>
  gvs (AllCaseEqs() :: bridge_guard) >> bridge_defeq >>
  simp [CL_checkOpaqueVal_FueledM_def, CL_Cached_Runs_pure_eq] >>
  bridge_bind >>
  bridge_bind >> simp [CL_Cached_Runs_pure_eq]
QED

(* Lean: ConLeche.Cached.checkQuotRecordC_spec  Verify_Cached_BridgeC.lean:217 *)
Theorem CL_Cached_checkQuotRecordC_spec:
  !(mode:CL_CheckMode) (env:CL_Env) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode F env s0 ==>
    (!(k:CL_QuotKind) (cv:CL_ConstantVal).
       CL_Triple_CheckCM (CL_Cached_checkQuotRecordC (CL_mkFEnv env) k cv) (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_FEnv) (s':CL_Cached_CState).
            CL_Cached_CSOK mode F env s' /\
            CL_Cached_Runs (CL_checkQuotRecord_FueledM env k cv) v.env /\
            v = CL_mkFEnv v.env))
Proof
rw [CL_Triple_CheckCM_run, CL_Cached_checkQuotRecordC_def, CL_Cached_mkFEnv_find_fun] >>
  gvs [CL_StateT_bind_throw, CL_StateT_throw_apply, CL_Cached_installBasisDeclF_pushC, CL_StateT_if_apply] >>
  gvs [CL_StateT_bind_ok, CL_installBasisDecl_CheckCM_def, CL_StateT_bind_throw,
       CL_StateT_throw_apply, CL_StateT_pure_apply, CL_StateT_if_apply, AllCaseEqs(), CL_mkFEnv_env] >>
  simp [CL_Cached_Runs_def, CL_checkQuotRecord_datF, CL_checkQuotRecord_CheckM_def,
        CL_installBasisDecl_CheckM_def]
QED

Triviality bridge_constant_ok[simp]:
  CL_FueledM_ok (CL_checkConstantVal_FueledM (CL_fueledOpsM mode) env cv a b c)
Proof
  bridge_mono [CL_checkConstantVal_FueledM_def]
QED

Triviality bridge_defn_ok[simp]:
  CL_FueledM_ok (CL_checkDefnVal_FueledM (CL_fueledOpsM mode) env cv value hint)
Proof
  bridge_mono [CL_checkDefnVal_FueledM_def]
QED

Triviality bridge_thm_ok[simp]:
  CL_FueledM_ok (CL_checkThmVal_FueledM (CL_fueledOpsM mode) env cv value)
Proof
  bridge_mono [CL_checkThmVal_FueledM_def]
QED

Triviality bridge_opaque_ok[simp]:
  CL_FueledM_ok (CL_checkOpaqueVal_FueledM (CL_fueledOpsM mode) env cv value)
Proof
  bridge_mono [CL_checkOpaqueVal_FueledM_def]
QED

Triviality bridge_reduce_ok[simp]:
  CL_FueledM_ok (CL_checkReducePin_FueledM (CL_fueledOpsM mode) env env2 c value)
Proof
  bridge_mono [CL_checkReducePin_FueledM_def]
QED

Triviality bridge_nat_eqs_ok[simp]:
  !eqs. CL_FueledM_ok (CL_certifyNatEqs_FueledM (CL_fueledOpsM mode) env eqs)
Proof
  Induct >> bridge_mono [CL_certifyNatEqs_FueledM_def]
QED

Triviality bridge_type_pins_ok[simp]:
  !pins. CL_FueledM_ok (CL_checkTypePins_FueledM (CL_fueledOpsM mode) env pins)
Proof
  Induct >> bridge_mono [CL_checkTypePins_FueledM_def]
QED

Triviality bridge_divcert_ok[simp]:
  !ss ps. CL_FueledM_ok (CL_checkDivModCerts_FueledM (CL_fueledOpsM mode) env c value ss ps)
Proof
  Induct_on `ss` >> rpt gen_tac >> Cases_on `ps` >>
  TRY (PairCases_on `h`) >> bridge_mono [CL_checkDivModCerts_FueledM_def]
QED

Triviality bridge_divat_ok[simp]:
  CL_FueledM_ok (CL_checkDivModPinAt_FueledM (CL_fueledOpsM mode) env c value p)
Proof
  bridge_mono [CL_checkDivModPinAt_FueledM_def]
QED

Triviality bridge_divloop_ok[simp]:
  !pins tried. CL_FueledM_ok (CL_checkDivModPinLoop_FueledM (CL_fueledOpsM mode) env c value pins tried)
Proof
  Induct >> bridge_mono [CL_checkDivModPinLoop_FueledM_def]
QED

Triviality bridge_div_ok[simp]:
  CL_FueledM_ok (CL_checkDivModPin_FueledM (CL_fueledOpsM mode) pins env env2 c)
Proof
  rw [CL_checkDivModPin_FueledM_def] >>
  Cases_on `CL_Env_findQ env2 c` >> simp bridge_ok_simp >>
  Cases_on `x` >> simp bridge_ok_simp
QED

Triviality bridge_self_find:
  CL_Env_findQ <|consts := CL_ConstantInfo_defnInfo cv value hint :: env.consts; tables := env.tables|> cv.name =
  SOME (CL_ConstantInfo_defnInfo cv value hint)
Proof
  mp_tac (Q.SPECL [`CL_ConstantInfo_defnInfo cv value hint`, `env`] CL_Env_findQ_cons_self) >>
  simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.Cached.checkDeclKindC_spec  Verify_Cached_BridgeC.lean:247 *)
Theorem CL_Cached_checkDeclKindC_spec:
  !(pins:CL_NatOpPinSet list) (env:CL_Env) (s0:CL_Cached_CState).
    CL_EnvWF env ==>
    CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
    (!(pd:CL_Declaration).
       (!(block:CL_ConstantInfo list) (nP:num). pd <> CL_Declaration_indDecl block nP) ==>
       CL_Triple_CheckCM (CL_Cached_checkDeclKindC CL_CheckMode_verified pins (CL_mkFEnv env) pd)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_FEnv) (s':CL_Cached_CState).
            CL_Cached_CSOK CL_CheckMode_verified F env s' /\
            CL_Cached_Runs (CL_checkDeclKind_FueledM (CL_fueledOpsM CL_CheckMode_verified) pins env pd) v.env /\
            v = CL_mkFEnv v.env))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  namedCases_on `pd` ["cv", "cv value hint", "cv value", "cv value", "block nP", "k cv"] >>
  gvs [CL_Triple_CheckCM_run, CL_Cached_checkDeclKindC_def,
        CL3_Verify_BridgeDecl_18Theory.CL_checkDeclKind_CheckM_def] >>
  rpt (gen_tac ORELSE disch_tac)
  >~ [`CL_checkConstantVal_FueledM _ _ _ F F T`] >-
    (Cases_on `cv.name = CL_quotSoundName` >> fs []
     >- (bridge_use CL_Cached_checkQuotRecordC_spec >> simp []) >>
     bridge_next >> bridge_use CL_Cached_checkConstantValC_spec >>
     gvs [CL_stdAxiomOkF_eq, CL_trustCompilerOkF_eq, CL_ofReduceAxOkF_eq] >>
     rpt (IF_CASES_TAC >> gvs [CL_StateT_if_apply, CL_StateT_throw_apply, CL_StateT_pure_apply,
                             CL_push_mkFEnv, CL_mkFEnv_env]) >>
     bridge_bind >> simp [CL_Cached_Runs_pure_eq])
  >~ [`CL_checkThmVal_FueledM _ _ _ _`] >-
    (bridge_next >> bridge_use CL_Cached_checkConstantValC_spec >>
     bridge_next >> bridge_use CL_Cached_checkThmValCI_spec >>
     gvs [CL_StateT_pure_apply, CL_push_mkFEnv, CL_mkFEnv_env] >>
     bridge_bind)
  >~ [`CL_checkOpaqueVal_FueledM _ _ _ _`] >-
    (bridge_next >> bridge_use CL_Cached_checkConstantValC_spec >>
     bridge_next >> bridge_use CL_Cached_checkOpaqueValCI_spec >>
     gvs [CL_Cached_checkReducePinC_overlay] >>
     Cases_on `MEM cv.name CL_reduceOpNames` >> fs []
     >- (bridge_next >> bridge_use CL_Cached_checkReducePinS_spec >>
         gvs [CL_StateT_pure_apply, CL_push_mkFEnv, CL_mkFEnv_env] >>
         bridge_bind >>
         bridge_bind >>
         bridge_bind >> simp [CL_Cached_Runs_pure_eq])
     >- (gvs [CL_StateT_pure_apply, CL_push_mkFEnv, CL_mkFEnv_env] >>
         bridge_bind >>
         bridge_bind >>
         simp [CL_Cached_Runs_pure_eq]))
  >~ [`CL_checkDefnVal_FueledM _ _ _ _ _`] >-
    (bridge_next >> bridge_use CL_Cached_checkConstantValC_spec >>
     bridge_next >> bridge_use CL_Cached_checkDefnValCI_spec >>
     gvs [CL_Cached_checkDivModPinC_overlay, CL_Cached_findQ_overlay_mkFEnv,
          CL_Cached_natOpGuardF_overlay, CL_Cached_natOpStoredOkF_overlay, bridge_self_find] >>
     Cases_on `MEM cv.name CL_natOpNames` >> fs []
     >- (fs (AllCaseEqs() :: bridge_guard) >> bridge_next >>
         bridge_use CL_Cached_certifyNatOpEqsS_spec >> gvs (AllCaseEqs() :: bridge_guard) >>
         Cases_on `MEM cv.name CL_natDivModNames` >> fs []
         >- (bridge_next >> bridge_use CL_Cached_checkDivModPinConsS_spec >>
             gvs [CL_StateT_pure_apply, CL_push_mkFEnv, CL_mkFEnv_env] >>
             bridge_bind >>
             bridge_bind >>
             simp [bridge_self_find] >> bridge_bind >> bridge_bind >>
             simp [CL_Cached_Runs_pure_eq])
         >- (gvs [CL_StateT_pure_apply, CL_push_mkFEnv, CL_mkFEnv_env] >>
             bridge_bind >>
             bridge_bind >>
             simp [bridge_self_find] >> bridge_bind >> simp [CL_Cached_Runs_pure_eq])) >>
     Cases_on `MEM cv.name CL_natDivModNames` >> fs []
     >- (bridge_next >> bridge_use CL_Cached_checkDivModPinConsS_spec >>
         gvs [CL_StateT_pure_apply, CL_push_mkFEnv, CL_mkFEnv_env] >>
         bridge_bind >>
         bridge_bind >>
         bridge_bind >> simp [CL_Cached_Runs_pure_eq])
     >- (gvs [CL_StateT_pure_apply, CL_push_mkFEnv, CL_mkFEnv_env] >>
         bridge_bind >>
         bridge_bind >>
         simp [CL_Cached_Runs_pure_eq]))
  >~ [`CL_checkQuotRecord_FueledM env k cv`] >-
    (bridge_use CL_Cached_checkQuotRecordC_spec >> simp [])
QED
