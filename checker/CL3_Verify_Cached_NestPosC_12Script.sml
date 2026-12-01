Theory CL3_Verify_Cached_NestPosC_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT3_Cached_CheckerC CLT_Kernel_Env CLT3_Kernel_ExprOps CLT3_Kernel_CheckerBase
  CLT_Verify_EnvWF CLT3_Cached_StateC CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BridgeDecl_1
  CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4 CL3_Verify_BridgeDecl_5
  CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8 CL3_Verify_BridgeDecl_9
  CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12 CL3_Verify_BridgeDecl_13
  CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16 CL3_Verify_BridgeDecl_17
  CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Verify_Inductives_NestScope_1
  CL3_Verify_Inductives_NestScope_2 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3
  CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_NestPosC_1
  CL3_Verify_Cached_NestPosC_2 CL3_Verify_Cached_NestPosC_3 CL3_Verify_Cached_NestPosC_4
  CL3_Verify_Cached_NestPosC_5 CL3_Verify_Cached_NestPosC_6 CL3_Verify_Cached_NestPosC_7
  CL3_Verify_Cached_NestPosC_8 CL3_Verify_Cached_NestPosC_9 CL3_Verify_Cached_NestPosC_10
  CL3_Verify_Cached_NestPosC_11 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* FueledM monotonicity is a subtype property in Lean; in HOL it must
   be established explicitly before composing successful runs. *)
Theorem nest_unwrap_ok[local]:
  CL_FueledM_ok (CL_unwrapOr_FueledM o1 err)
Proof
  Cases_on `o1` >> simp [CL_unwrapOr_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem nest_lift_ok[local]:
  CL_FueledM_ok (CL_liftFueled_FueledM what o1)
Proof
  Cases_on `o1` >> simp [CL_liftFueled_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem nest_fueled_ops_ok[local]:
  (!env d e. CL_FueledM_ok ((CL_fueledOpsM mode).whnf env d e)) /\
  (!env d e. CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e)) /\
  (!env d e. CL_FueledM_ok ((CL_fueledOpsM mode).ensureSort env d e)) /\
  (!env d a b. CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d a b))
Proof
  rw [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
  metis_tac [CL_whnf_mono, CL_inferTypeCore_mono, CL_ensureSortCore_mono, CL_isDefEqCore_mono]
QED

Theorem nest_fuel_throw_bind[local]:
  CL_FueledM_bind (CL_FueledM_throw err) f = CL_FueledM_throw err
Proof
  simp [FUN_EQ_THM, CL_FueledM_bind_def, CL_FueledM_throw_def, CL_Except_bind_simps]
QED

local
  val fuel_base = [CL_FueledM_ok_pure, CL_FueledM_ok_throw, nest_unwrap_ok,
                   nest_lift_ok, nest_fueled_ops_ok, nest_fuel_throw_bind, ELIM_UNCURRY];
in
  fun nest_fuel ths =
    rpt (CHANGED_TAC (simp (ths @ fuel_base)) ORELSE
         gen_tac ORELSE
         (irule CL_FueledM_ok_bind >> conj_tac) ORELSE
         (COND_CASES_TAC >> simp [ELIM_UNCURRY]) ORELSE
         (BasicProvers.CASE_TAC >> simp [ELIM_UNCURRY]));
end

Theorem fuel_whnfTelescope[local]:
  !n i e. CL_FueledM_ok (CL_whnfTelescope_FueledM (CL_fueledOpsM mode) env i n e)
Proof
  Induct_on `n` >>
  simp [Once CL_whnfTelescope_FueledM_def, ELIM_UNCURRY] >>
  nest_fuel []
QED

Theorem fuel_reducedFormer[local]:
  CL_FueledM_ok (CL_reducedFormer_FueledM (CL_fueledOpsM mode) env cv n)
Proof
  simp [Once CL_reducedFormer_FueledM_def, ELIM_UNCURRY] >>
  nest_fuel [fuel_whnfTelescope]
QED

Theorem fuel_familyTelescope[local]:
  CL_FueledM_ok (CL_familyTelescope_FueledM (CL_fueledOpsM mode) env cv caps)
Proof
  simp [Once CL_familyTelescope_FueledM_def, ELIM_UNCURRY] >>
  nest_fuel [fuel_reducedFormer]
QED

Theorem fuel_checkSpineAt[local]:
  !args t. CL_FueledM_ok (CL_checkSpineAt_FueledM (CL_fueledOpsM mode) env d t args)
Proof
  Induct_on `args` >>
  simp [Once CL_checkSpineAt_FueledM_def, ELIM_UNCURRY] >>
  nest_fuel []
QED

Theorem fuel_familyKeyCheck[local]:
  CL_FueledM_ok (CL_familyKeyCheck_FueledM (CL_fueledOpsM mode) env findQ d c us ds)
Proof
  simp [Once CL_familyKeyCheck_FueledM_def, ELIM_UNCURRY] >>
  nest_fuel [fuel_familyTelescope, fuel_checkSpineAt]
QED

Theorem fuel_familyKeyChecks[local]:
  !cs. CL_FueledM_ok (CL_familyKeyChecks_FueledM (CL_fueledOpsM mode) env findQ d us ds cs)
Proof
  Induct_on `cs` >>
  simp [Once CL_familyKeyChecks_FueledM_def, ELIM_UNCURRY] >>
  nest_fuel [fuel_familyKeyCheck]
QED

Theorem fuel_nestInstType[local]:
  CL_FueledM_ok (CL_nestInstType_FueledM ctx (CL_fueledOpsM mode) env hi key)
Proof
  simp [Once CL_nestInstType_FueledM_def, ELIM_UNCURRY] >>
  nest_fuel [fuel_familyTelescope]
QED

Theorem fuel_nestGroupCtors[local]:
  !cs. CL_FueledM_ok (CL_nestGroupCtors_FueledM ctx nPc cs)
Proof
  Induct_on `cs` >>
  simp [Once CL_nestGroupCtors_FueledM_def, ELIM_UNCURRY] >>
  nest_fuel []
QED

Theorem fuel_nestFields[local]:
  (!a b c d e. CL_FueledM_ok (rec a b c d e)) ==> !nF j cur st. CL_FueledM_ok (CL_nestFields_FueledM rec prog base err nF j cur st)
Proof
  strip_tac >>
  Induct_on `nF` >>
  simp [Once CL_nestFields_FueledM_def, ELIM_UNCURRY] >>
  nest_fuel []
QED

Theorem fuel_nestCtors[local]:
  (!a b c d e f. CL_FueledM_ok (rec a b c d e f)) ==> !ctors st. CL_FueledM_ok (CL_nestCtors_FueledM ctx (CL_fueledOpsM mode) env rec prog hi us ds names holes ctors st)
Proof
  strip_tac >>
  Induct_on `ctors` >> rpt gen_tac >>
  TRY (PairCases_on `h`) >>
  simp [Once CL_nestCtors_FueledM_def, ELIM_UNCURRY] >>
  nest_fuel [fuel_nestFields]
QED

Theorem fuel_nestGrowGroup[local]:
  !cs grp. CL_FueledM_ok (CL_nestGrowGroup_FueledM ctx (CL_fueledOpsM mode) env hi us ds cs grp)
Proof
  Induct_on `cs` >>
  simp [Once CL_nestGrowGroup_FueledM_def, ELIM_UNCURRY] >>
  nest_fuel [fuel_nestInstType]
QED

Theorem fuel_nestFrame[local]:
  (!a b c d e. CL_FueledM_ok (rec a b c d e)) ==> CL_FueledM_ok (CL_nestFrame_FueledM ctx (CL_fueledOpsM mode) env rec prog hi us ds nPc grp st)
Proof
  strip_tac >>
  simp [Once CL_nestFrame_FueledM_def, ELIM_UNCURRY] >>
  nest_fuel [fuel_familyKeyChecks, fuel_nestGroupCtors, fuel_nestCtors]
QED

(* Lean: ConLeche.Cached.nestContNewS_spec  Verify_Cached_NestPosC.lean:434 *)
Theorem CL_Cached_nestContNewS_spec:
  !(env:CL_Env) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) (rec':CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    (!(a0:CL_NestHole list) (a1:num) (a2:num) (a3:CL_Expr) (a4:CL_NestState).
       CL_FueledM_ok (rec' a0 a1 a2 a3 a4)) ==>
    CL_EnvWF env ==>
    (!(ctx:CL_NestCtx).
       CL_NestCtxOk ctx ==>
       CL_Cached_RecSpec CL_CheckMode_verified env rec rec' ==>
       (!(prog:CL_NestHole list) (kb:num) (n:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (nPc:num).
          CL_Cached_AllWS (CL_NestCtx_hiAt ctx (LENGTH prog)) ds ==>
          (!(cty:CL_Expr).
             CL_Cached_InstWS ds cty ==>
             (!(st:CL_NestState) (s0:CL_Cached_CState).
                CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
                CL_Triple_CheckCM
                  (CL_nestContNew_CheckCM ctx (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
                     env
                     rec
                     prog
                     kb
                     n
                     us
                     ds
                     nPc
                     cty
                     st)
                  (\(s:CL_Cached_CState). s = s0)
                  (\(v:CL_NestFieldKind # CL_NestState) (s':CL_Cached_CState).
                     CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                     CL_Cached_Runs
                       (CL_nestContNew_FueledM ctx (CL_fueledOpsM CL_CheckMode_verified) env rec' prog kb n
                          us
                          ds
                          nPc
                          cty
                          st)
                       v)))))
Proof
  simp [CL_Triple_CheckCM_run] >> rpt (gen_tac ORELSE disch_tac) >>
  fs [CL_nestContNew_CheckCM_def, CL_StateT_bind_ok, CL_StateT_pure_apply] >>
  qmatch_asmsub_abbrev_tac `CL_nestFrame_CheckCM _ _ _ _ _ _ _ _ _ grp st1` >>
  `CL_Cached_AllWS (CL_NestCtx_hiAt ctx (LENGTH (CL_nestWalkStack ctx prog ds))) ds`
    by metis_tac [CL_Cached_allWS_nestWalkStack] >>
  `CL_Cached_ListAll (CL_Cached_GrpWS ds) [(n,cty)]`
    by fs [CL_Cached_ListAll_def, CL_Cached_GrpWS_def] >>
  mp_tac (Q.SPEC `env` CL_Cached_nestGrowGroupS_spec) >>
  simp [] >>
  disch_then (qspec_then `ctx` mp_tac) >> simp [] >>
  disch_then (qspecl_then [`CL_NestCtx_hiAt ctx (LENGTH (CL_nestWalkStack ctx prog ds))`,
                            `us`, `ds`, `CL_nestFrameMates ctx n`, `[(n,cty)]`, `s0`] mp_tac) >>
  simp [CL_Triple_CheckCM_run] >>
  strip_tac >>
  mp_tac (Q.SPECL [`env`,`rec`,`rec'`] CL_Cached_nestFrameS_spec) >> simp [] >>
  disch_then (qspec_then `ctx` mp_tac) >> simp [] >>
  disch_then (qspecl_then [`CL_nestWalkStack ctx prog ds`,
                            `CL_NestCtx_hiAt ctx (LENGTH (CL_nestWalkStack ctx prog ds))`,
                            `us`, `ds`, `nPc`] mp_tac) >> simp [] >>
  disch_then (qspecl_then [`grp`,`st1`,`s1`] mp_tac) >> simp [CL_Triple_CheckCM_run] >>
  strip_tac >>
  gvs [CL_nestContNew_FueledM_def] >>
  irule CL_Cached_Runs_bind >>
  fs [Abbr `st1`, fuel_nestGrowGroup] >> conj_tac
  >- (gen_tac >> irule CL_FueledM_ok_bind >> simp [fuel_nestFrame, CL_FueledM_ok_pure]) >>
  qexists_tac `grp` >> simp [] >>
  irule CL_Cached_Runs_bind >> simp [fuel_nestFrame, CL_FueledM_ok_pure, CL_Cached_Runs_pure_eq] >>
  qexists_tac `st2` >> simp []
QED

(* Lean: ConLeche.Cached.nestContKeyS_spec  Verify_Cached_NestPosC.lean:447 *)
Theorem CL_Cached_nestContKeyS_spec:
  !(env:CL_Env) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> CL_Cached_CState -> (CL_CheckError, (CL_NestFieldKind # (CL_Expr # CL_NestState)) # CL_Cached_CState) CL_Except) (rec':CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> num -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    (!(a0:CL_NestHole list) (a1:num) (a2:num) (a3:CL_Expr) (a4:CL_NestState).
       CL_FueledM_ok (rec' a0 a1 a2 a3 a4)) ==>
    CL_EnvWF env ==>
    (!(ctx:CL_NestCtx).
       CL_NestCtxOk ctx ==>
       CL_Cached_RecSpec CL_CheckMode_verified env rec rec' ==>
       (!(prog:CL_NestHole list) (kb:num) (n:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (nPc:num).
          CL_Cached_AllWS (CL_NestCtx_hiAt ctx (LENGTH prog)) ds ==>
          (!(cty:CL_Expr).
             CL_Cached_InstWS ds cty ==>
             (!(st:CL_NestState) (s0:CL_Cached_CState).
                CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
                CL_Triple_CheckCM
                  (CL_nestContKey_CheckCM ctx (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env))
                     env
                     rec
                     prog
                     kb
                     n
                     us
                     ds
                     nPc
                     cty
                     st)
                  (\(s:CL_Cached_CState). s = s0)
                  (\(v:CL_NestFieldKind # CL_NestState) (s':CL_Cached_CState).
                     CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                     CL_Cached_Runs
                       (CL_nestContKey_FueledM ctx (CL_fueledOpsM CL_CheckMode_verified) env rec' prog kb n
                          us
                          ds
                          nPc
                          cty
                          st)
                       v)))))
Proof
  simp [CL_Triple_CheckCM_run, CL_nestContKey_CheckCM_def, CL_nestContKey_FueledM_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  gvs [CL_StateT_if_apply] >>
  Cases_on `MEM (<| cname := n; lvls := us; ds := ds |> : CL_NestKey) st.active` >>
  gvs [CL_StateT_throw_apply] >>
  IF_CASES_TAC >>
  gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  mp_tac (Q.SPECL [`env`,`rec`,`rec'`] CL_Cached_nestContNewS_spec) >> simp [] >>
  disch_then (qspec_then `ctx` mp_tac) >> simp [] >>
  disch_then (qspecl_then [`prog`,`kb`,`n`,`us`,`ds`,`nPc`] mp_tac) >> simp [] >>
  disch_then (qspec_then `cty` mp_tac) >> simp [] >>
  disch_then (qspecl_then [`st`,`s0`] mp_tac) >> simp [CL_Triple_CheckCM_run]
QED
