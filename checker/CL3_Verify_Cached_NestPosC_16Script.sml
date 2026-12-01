Theory CL3_Verify_Cached_NestPosC_16
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT3_Cached_CheckerC CLT_Kernel_Env CLT3_Kernel_CheckerBase CLT_Verify_EnvWF
  CLT3_Cached_StateC CLT3_Kernel_Name CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_BridgeDecl_1 CL3_Verify_BridgeDecl_2 CL3_Verify_BridgeDecl_3 CL3_Verify_BridgeDecl_4
  CL3_Verify_BridgeDecl_5 CL3_Verify_BridgeDecl_6 CL3_Verify_BridgeDecl_7 CL3_Verify_BridgeDecl_8
  CL3_Verify_BridgeDecl_9 CL3_Verify_BridgeDecl_10 CL3_Verify_BridgeDecl_11 CL3_Verify_BridgeDecl_12
  CL3_Verify_BridgeDecl_13 CL3_Verify_BridgeDecl_14 CL3_Verify_BridgeDecl_15 CL3_Verify_BridgeDecl_16
  CL3_Verify_BridgeDecl_17 CL3_Verify_BridgeDecl_18 CL3_Verify_BridgeDecl_19 CL3_Verify_Inductives_NestScope_1
  CL3_Verify_Inductives_NestScope_2 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3
  CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_NestPosC_1
  CL3_Verify_Cached_NestPosC_2 CL3_Verify_Cached_NestPosC_3 CL3_Verify_Cached_NestPosC_4
  CL3_Verify_Cached_NestPosC_5 CL3_Verify_Cached_NestPosC_6 CL3_Verify_Cached_NestPosC_7
  CL3_Verify_Cached_NestPosC_8 CL3_Verify_Cached_NestPosC_9 CL3_Verify_Cached_NestPosC_10
  CL3_Verify_Cached_NestPosC_11 CL3_Verify_Cached_NestPosC_12 CL3_Verify_Cached_NestPosC_13
  CL3_Verify_Cached_NestPosC_14 CL3_Verify_Cached_NestPosC_15
  CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Monotonicity is implicit in Lean's FueledM subtype. *)
Theorem nest_fuel_ops_ok[local]:
  (!mode env d e. CL_FueledM_ok ((CL_fueledOpsM mode).whnf env d e)) /\
  (!mode env d e. CL_FueledM_ok ((CL_fueledOpsM mode).inferType env d e)) /\
  (!mode env d e. CL_FueledM_ok ((CL_fueledOpsM mode).ensureSort env d e)) /\
  (!mode env d a b. CL_FueledM_ok ((CL_fueledOpsM mode).isDefEq env d a b))
Proof
  simp [CL_fueledOpsM_def, CL_FueledM_ok_def] >>
  metis_tac [CL_whnf_mono, CL_inferTypeCore_mono, CL_ensureSortCore_mono, CL_isDefEqCore_mono]
QED

Theorem nest_fuel_option_ok[local]:
  (!x e. CL_FueledM_ok (CL_unwrapOr_FueledM x e)) /\
  (!w y. CL_FueledM_ok (CL_liftFueled_FueledM w y))
Proof
  conj_tac >> rpt gen_tac >| [Cases_on `x`, Cases_on `y`] >>
  simp [CL_unwrapOr_FueledM_def, CL_liftFueled_FueledM_def,
        CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem nest_fuel_bind_throw[local]:
  CL_FueledM_bind (CL_FueledM_throw e) k = CL_FueledM_throw e
Proof
  simp [CL_FueledM_bind_def, CL_FueledM_throw_def, CL_Except_bind_simps]
QED

(* Split only the outer control expression, not matches under binds. *)
fun nest_fuel_control (g as (_,w)) =
  let val t = rand w in
    if boolSyntax.is_cond t then
      let val (c,_,_) = boolSyntax.dest_cond t in
        (STRUCT_CASES_TAC (SPEC c boolTheory.BOOL_CASES_AX) >> simp []) g
      end
    else
      let val (_,x,_) = TypeBase.dest_case t in
        ((Cases_on `^x` >> simp []) g)
      end
  end;

fun nest_fuel_tac lemmas =
  let val ss = [LET_THM, pairTheory.ELIM_UNCURRY, nest_fuel_ops_ok,
                nest_fuel_option_ok, nest_fuel_bind_throw, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
      val step = FIRST [CHANGED_TAC (simp ss), FIRST_ASSUM MATCH_ACCEPT_TAC,
                        irule CL_FueledM_ok_bind,
                        FIRST (map irule lemmas),
                        GEN_TAC, CONJ_TAC, nest_fuel_control]
  in rpt step end;

Theorem nest_fuel_whnfTelescope_ok[local]:
  !n i e.
    CL_FueledM_ok (CL_whnfTelescope_FueledM (CL_fueledOpsM mode) env i n e)
Proof
  Induct_on `n` >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [CL_whnfTelescope_FueledM_def] >> nest_fuel_tac []
QED

Theorem nest_fuel_reducedFormer_ok[local]:
  CL_FueledM_ok (CL_reducedFormer_FueledM (CL_fueledOpsM mode) env cv n)
Proof
  PURE_ONCE_REWRITE_TAC [CL_reducedFormer_FueledM_def] >> nest_fuel_tac [nest_fuel_whnfTelescope_ok]
QED

Theorem nest_fuel_familyTelescope_ok[local]:
  CL_FueledM_ok (CL_familyTelescope_FueledM (CL_fueledOpsM mode) env cv caps)
Proof
  PURE_ONCE_REWRITE_TAC [CL_familyTelescope_FueledM_def] >> nest_fuel_tac [nest_fuel_reducedFormer_ok]
QED

Theorem nest_fuel_checkSpineAt_ok[local]:
  !args t.
    CL_FueledM_ok (CL_checkSpineAt_FueledM (CL_fueledOpsM mode) env d t args)
Proof
  Induct_on `args` >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [CL_checkSpineAt_FueledM_def] >> nest_fuel_tac []
QED

Theorem nest_fuel_familyKeyCheck_ok[local]:
  CL_FueledM_ok (CL_familyKeyCheck_FueledM (CL_fueledOpsM mode) env findQ d c us ds)
Proof
  PURE_ONCE_REWRITE_TAC [CL_familyKeyCheck_FueledM_def] >> nest_fuel_tac [nest_fuel_checkSpineAt_ok, nest_fuel_familyTelescope_ok]
QED

Theorem nest_fuel_familyKeyChecks_ok[local]:
  !cs.
    CL_FueledM_ok (CL_familyKeyChecks_FueledM (CL_fueledOpsM mode) env findQ d us ds cs)
Proof
  Induct_on `cs` >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [CL_familyKeyChecks_FueledM_def] >> nest_fuel_tac [nest_fuel_familyKeyCheck_ok]
QED

Theorem nest_fuel_nestInstType_ok[local]:
  CL_FueledM_ok (CL_nestInstType_FueledM ctx (CL_fueledOpsM mode) env hi key)
Proof
  PURE_ONCE_REWRITE_TAC [CL_nestInstType_FueledM_def] >> nest_fuel_tac [nest_fuel_familyTelescope_ok]
QED

Theorem nest_fuel_nestFields_ok[local]:
  (!a0 a1 a2 a3 a4. CL_FueledM_ok (rec a0 a1 a2 a3 a4)) ==>
  !nF j cur st.
    CL_FueledM_ok (CL_nestFields_FueledM rec prog base err nF j cur st)
Proof
  disch_tac >>
  Induct_on `nF` >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [CL_nestFields_FueledM_def] >> nest_fuel_tac []
QED

Theorem nest_fuel_nestCtors_ok[local]:
  (!a0 a1 a2 a3 a4 a5. CL_FueledM_ok (rec a0 a1 a2 a3 a4 a5)) ==>
  !cs st.
    CL_FueledM_ok (CL_nestCtors_FueledM ctx (CL_fueledOpsM mode) env rec prog hi us ds names holes cs st)
Proof
  disch_tac >>
  Induct_on `cs` >> rpt gen_tac >>
  TRY (PairCases_on `h`) >>
  PURE_ONCE_REWRITE_TAC [CL_nestCtors_FueledM_def] >> nest_fuel_tac [nest_fuel_nestFields_ok]
QED

Theorem nest_fuel_nestGrowGroup_ok[local]:
  !cs grp.
    CL_FueledM_ok (CL_nestGrowGroup_FueledM ctx (CL_fueledOpsM mode) env hi us ds cs grp)
Proof
  Induct_on `cs` >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [CL_nestGrowGroup_FueledM_def] >> nest_fuel_tac [nest_fuel_nestInstType_ok]
QED

Theorem nest_fuel_nestGroupCtors_ok[local]:
  CL_FueledM_ok (CL_nestGroupCtors_FueledM ctx nPc cs)
Proof
  simp [CL_FueledM_ok_def, CL_nestGroupCtors_datF]
QED

Theorem nest_fuel_nestFrame_ok[local]:
  (!a0 a1 a2 a3 a4. CL_FueledM_ok (rec a0 a1 a2 a3 a4)) ==>
  CL_FueledM_ok (CL_nestFrame_FueledM ctx (CL_fueledOpsM mode) env rec prog hi us ds nPc grp st)
Proof
  disch_tac >>
  PURE_ONCE_REWRITE_TAC [CL_nestFrame_FueledM_def] >> nest_fuel_tac [nest_fuel_nestCtors_ok, nest_fuel_familyKeyChecks_ok, nest_fuel_nestGroupCtors_ok]
QED

Theorem nest_fuel_nestContNew_ok[local]:
  (!a0 a1 a2 a3 a4. CL_FueledM_ok (rec a0 a1 a2 a3 a4)) ==>
  CL_FueledM_ok (CL_nestContNew_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us ds nPc cty st)
Proof
  disch_tac >>
  PURE_ONCE_REWRITE_TAC [CL_nestContNew_FueledM_def] >> nest_fuel_tac [nest_fuel_nestFrame_ok, nest_fuel_nestGrowGroup_ok]
QED

Theorem nest_fuel_nestContKey_ok[local]:
  (!a0 a1 a2 a3 a4. CL_FueledM_ok (rec a0 a1 a2 a3 a4)) ==>
  CL_FueledM_ok (CL_nestContKey_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us ds nPc cty st)
Proof
  disch_tac >>
  PURE_ONCE_REWRITE_TAC [CL_nestContKey_FueledM_def] >> nest_fuel_tac [nest_fuel_nestContNew_ok]
QED

Theorem nest_fuel_nestCont_ok[local]:
  (!a0 a1 a2 a3 a4. CL_FueledM_ok (rec a0 a1 a2 a3 a4)) ==>
  CL_FueledM_ok (CL_nestCont_FueledM ctx (CL_fueledOpsM mode) env rec prog kb n us args st)
Proof
  disch_tac >>
  PURE_ONCE_REWRITE_TAC [CL_nestCont_FueledM_def] >> nest_fuel_tac [nest_fuel_nestContKey_ok, nest_fuel_nestInstType_ok]
QED

Theorem nest_fuel_nestPos_ok[local]:
  !fuel prog dep kb e st.
    CL_FueledM_ok (CL_nestPos_FueledM (CL_fueledOpsM mode) env ctx fuel prog dep kb e st)
Proof
  Induct_on `fuel` >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [CL_nestPos_FueledM_def] >> nest_fuel_tac [nest_fuel_nestCont_ok]
QED

Theorem nest_fuel_nestRoot_ok[local]:
  !css st.
    CL_FueledM_ok (CL_nestRoot_FueledM (CL_fueledOpsM mode) env ctx holes css st)
Proof
  Induct_on `css` >> rpt gen_tac >>
  PURE_ONCE_REWRITE_TAC [CL_nestRoot_FueledM_def] >> nest_fuel_tac [nest_fuel_nestCtors_ok, nest_fuel_nestPos_ok]
QED

Theorem nest_root_runs_cons[local]:
  CL_FueledM_ok m /\ CL_FueledM_ok (k t) /\
  CL_Cached_Runs m (x,t) /\ CL_Cached_Runs (k t) (y,u) ==>
  CL_Cached_Runs
    (CL_FueledM_bind m (\(a,b). CL_FueledM_bind (k b)
      (\(c,d). CL_FueledM_pure (a::c,d)))) (x::y,u)
Proof
  rw [CL_Cached_Runs_def, CL_FueledM_ok_def] >>
  rename1 `m f = CL_Except_ok _` >>
  rename1 `k t g = CL_Except_ok _` >>
  `f <= f + g /\ g <= f + g` by decide_tac >>
  qexists_tac `f + g` >>
  `m (f + g) = CL_Except_ok (x,t)` by metis_tac [] >>
  `k t (f + g) = CL_Except_ok (y,u)` by metis_tac [] >>
  simp [CL_FueledM_bind_def, CL_FueledM_pure_def, CL_Except_bind_ok]
QED

Theorem nest_root_ctors_spec[local]:
  !env ctx holes s0 cs st.
  CL_EnvWF env /\ CL_NestCtxOk ctx /\
  CL_Cached_AllWS (CL_NestCtx_hiAt ctx 0) ctx.params /\
  CL_Cached_AllWS (CL_NestCtx_hiAt ctx 0) holes /\
  LENGTH ctx.names <= LENGTH holes /\
  CL_Cached_CSOK CL_CheckMode_verified F env s0 /\
  CL_Cached_ListAll CL_Cached_CtorClosed cs ==>
  CL_Triple_CheckCM
    (CL_nestCtors_CheckCM ctx (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env
      (\e. CL_nestPos_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env ctx (CL_whnfWalkFuel e))
      [] (CL_NestCtx_hiAt ctx 0) (MAP CL_Level_param ctx.lps) ctx.params ctx.names holes cs st)
    (\s. s = s0)
    (\v s'. CL_Cached_CSOK CL_CheckMode_verified F env s' /\
       CL_Cached_Runs
         (CL_nestCtors_FueledM ctx (CL_fueledOpsM CL_CheckMode_verified) env
          (\e. CL_nestPos_FueledM (CL_fueledOpsM CL_CheckMode_verified) env ctx (CL_whnfWalkFuel e))
          [] (CL_NestCtx_hiAt ctx 0) (MAP CL_Level_param ctx.lps) ctx.params ctx.names holes cs st) v /\
       CL_Cached_ListAll (CL_Cached_OutWS (CL_NestCtx_hiAt ctx 0)) (FST v))
Proof
  rpt gen_tac >> strip_tac >> irule CL_Cached_nestCtorsS_spec >>
  simp [nest_fuel_nestPos_ok, CL_Cached_nestPosS_spec]
QED

(* Lean: ConLeche.Cached.nestRootS_spec  Verify_Cached_NestPosC.lean:516 *)
Theorem CL_Cached_nestRootS_spec:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(ctx:CL_NestCtx).
       CL_NestCtxOk ctx ==>
       (!(holes:CL_Expr list).
          CL_Cached_HolesOk (CL_NestCtx_hiAt ctx 0) holes ==>
          LENGTH ctx.names <= LENGTH holes ==>
          CL_Cached_AllWS (CL_NestCtx_hiAt ctx 0) ctx.params ==>
          (!(css:(CL_ConstantVal # num) list list) (st:CL_NestState) (s0:CL_Cached_CState).
             CL_Cached_CSOK CL_CheckMode_verified F env s0 ==>
             CL_Cached_ListAll (CL_Cached_ListAll CL_Cached_CtorClosed) css ==>
             CL_Triple_CheckCM
               (CL_nestRoot_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env ctx
                  holes
                  css
                  st)
               (\(s:CL_Cached_CState). s = s0)
               (\(v:(CL_NestFieldKind list # CL_Expr) list list # CL_NestState) (s':CL_Cached_CState).
                  CL_Cached_CSOK CL_CheckMode_verified F env s' /\
                  CL_Cached_Runs
                    (CL_nestRoot_FueledM (CL_fueledOpsM CL_CheckMode_verified) env ctx holes css st)
                    v /\
                  CL_Cached_ListAll (CL_Cached_ListAll (CL_Cached_OutWS (CL_NestCtx_hiAt ctx 0))) (FST v)))))
Proof
  gen_tac >> disch_tac >> gen_tac >> disch_tac >> gen_tac >> ntac 3 disch_tac >>
  `CL_Cached_AllWS (CL_NestCtx_hiAt ctx 0) holes` by metis_tac [CL_Cached_HolesOk_allWS] >>
  Induct_on `css`
  >- simp [CL_Triple_CheckCM_run, CL_nestRoot_CheckCM_def, CL_nestRoot_FueledM_def,
           CL_StateT_pure_apply, CL_Cached_Runs_pure_eq, CL_Cached_ListAll_nil_eq] >>
  rpt gen_tac >> disch_tac >> rewrite_tac [CL_Cached_ListAll_cons_eq] >> strip_tac >>
  PURE_ONCE_REWRITE_TAC [CL_Triple_CheckCM_run] >>
  PURE_ONCE_REWRITE_TAC [CL_nestRoot_CheckCM_def] >>
  simp [Once CL_StateT_bind_ok, pairTheory.ELIM_UNCURRY] >>
  rpt gen_tac >> disch_then (qx_choose_then `hv` (qx_choose_then `s1` strip_assume_tac)) >>
  PairCases_on `hv` >>
  mp_tac (Q.SPECL [`env`,`ctx`,`holes`,`s0`,`h`,`st`]
    (REWRITE_RULE [CL_Triple_CheckCM_run] nest_root_ctors_spec)) >>
  impl_tac >- simp [] >>
  disch_then (mp_tac o Q.SPECL [`(hv0,hv1)`,`s1`]) >> simp [] >> strip_tac >>
  qpat_x_assum `!st s0. _` (mp_tac o Q.SPECL [`hv1`,`s1`]) >>
  simp [CL_Triple_CheckCM_run] >> disch_tac >>
  fs [Once CL_StateT_bind_ok, CL_StateT_pure_apply] >>
  rename1 `CL_nestRoot_CheckCM _ _ _ _ css hv1 s1 = CL_Except_ok (tv,s2)` >>
  PairCases_on `tv` >> gvs [] >>
  simp [CL_Cached_ListAll_cons_eq, Once CL_nestRoot_FueledM_def,
        pairTheory.ELIM_UNCURRY, LET_THM] >>
  irule (SIMP_RULE (srw_ss ()) [pairTheory.ELIM_UNCURRY] nest_root_runs_cons) >>
  simp [nest_fuel_nestRoot_ok, nest_fuel_nestCtors_ok, nest_fuel_nestPos_ok] >>
  qexists_tac `hv1` >> simp []
QED

(* Lean: ConLeche.Cached.nestUniformS_spec  Verify_Cached_NestPosC.lean:539 *)
Theorem CL_Cached_nestUniformS_spec:
  !(mode:CL_CheckMode) (env:CL_Env) (ctx:CL_NestCtx) (ctorss:(CL_ConstantVal # num) list list) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode F env s0 ==>
    CL_Triple_CheckCM (CL_nestUniform_CheckCM ctx ctorss) (\(s:CL_Cached_CState). s = s0)
      (\(v:unit) (s':CL_Cached_CState).
         CL_Cached_CSOK mode F env s' /\ CL_Cached_Runs (CL_nestUniform_FueledM ctx ctorss) v)
Proof
  rw [CL_Triple_CheckCM_run, CL_nestUniform_CheckCM_def,
      CL_nestUniform_FueledM_def] >>
  Cases_on `CL_List_findSomeQ (\xs. FIND (\x. ~CL_nestUniformOk ctx (FST x)) xs) ctorss` >>
  gvs [CL_StateT_pure_apply, CL_StateT_throw_apply,
       CL_Cached_Runs_def, CL_FueledM_pure_def]
QED
