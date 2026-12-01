Theory CL3_Verify_Cached_BinderLoopC_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_ExprOps CLT3_Kernel_Env CLT_Kernel_Env CLT3_Kernel_FEnv
  CLT3_Cached_CoreC CL_Verify_Abstract_1 CL_Verify_Shift_1 CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Cached_StateC
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_BinderLoop_1 CL3_Verify_BinderLoop_2 CL3_Verify_BinderLoop_3
  CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2 CL3_Verify_InferLeaves_3 CL3_Verify_InferLeaves_4
  CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6 CL3_Verify_InferLeaves_7 CL3_Verify_Cached_DiscC1_1
  CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5
  CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7 CL3_Verify_Cached_DiscC1_8 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_BetaSpine_1
  CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5
  CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9
  CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13
  CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16 CL3_Verify_BetaSpine_17
  CL3_Verify_BetaSpine_18 CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20 CL3_Verify_BetaSpine_21
  CL3_Verify_BetaSpine_22 CL3_Verify_BetaSpine_23 CL3_Verify_BetaSpine_24 CL3_Verify_BetaSpine_25
  CL3_Verify_BetaSpine_26 CL3_Verify_BetaSpine_27 CL3_Verify_BetaSpine_28 CL3_Verify_BetaSpine_29
  CL3_Verify_BetaSpine_30 CL3_Verify_BetaSpine_31 CL3_Verify_BetaSpine_32 CL3_Verify_BetaSpine_33
  CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_Cached_BinderLoopC_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.inferLamTail_atF  Verify_Cached_BinderLoopC.lean:139 *)
Theorem CL_Cached_inferLamTail_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (tyx:CL_Expr) (bodyx:CL_Expr) (FF:num).
    CL_FueledM_bind ((CL_fueledFns mode eager env).infer (d + 1) (CL_Expr_instantiate1 bodyx (CL_Expr_fvar d tyx) 0)) (\(bt:CL_Expr). CL_FueledM_pure (CL_Expr_forallE tyx (CL_Expr_abstract1 bt d 0)))
      FF =
      CL_Except_bind (CL_inferTypeCore mode eager env FF (d + 1) (CL_Expr_instantiate1 bodyx (CL_Expr_fvar d tyx) 0)) (\(bt:CL_Expr).
      CL_Except_ok (CL_Expr_forallE tyx (CL_Expr_abstract1 bt d 0)))
Proof
  simp [CL_FueledM_bind_def, CL_FueledM_pure_def, CL_fueledFns_def]
QED

(* Lean: ConLeche.Cached.inferLamsC_tail_sim  Verify_Cached_BinderLoopC.lean:150 *)
Theorem CL_Cached_inferLamsC_tail_sim:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (fuel:num) (b:CL_Expr) (t:CL_Expr) (fv:CL_Expr) (bodyx:CL_Expr) (tyx:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Cached_RelC b bodyx ==>
       CL_Cached_RelC t tyx ==>
       CL_Cached_RelC fv (CL_Expr_fvar d tyx) ==>
       CL_Expr_WScoped d tyx ==>
       CL_Expr_WScoped d bodyx ==>
       CL_Cached_SimC mode eager env s0 (CL_Cached_RelEC d)
         (CL_Cached_inferLamsI mode (CL_mkFEnv env) eager f F d fuel b 1 [fv] [t])
         (CL_FueledM_bind
            ((CL_fueledFns mode eager env).infer (d + 1) (CL_Expr_instantiate1 bodyx (CL_Expr_fvar d tyx) 0))
            (\(bt:CL_Expr). CL_FueledM_pure (CL_Expr_forallE tyx (CL_Expr_abstract1 bt d 0)))))
Proof
  REWRITE_TAC [CL_Cached_RelC_def, CL_Cached_SimC_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `b = bodyx` SUBST_ALL_TAC >>
  qpat_x_assum `fv = CL_Expr_fvar d tyx` SUBST_ALL_TAC >>
  qpat_x_assum `t = tyx` SUBST_ALL_TAC >>
  rename1 `CL_Except_ok (res,s1)` >>
  `CL_Expr_WScoped (d + 1)
     (CL_Expr_instantiate1 bodyx (CL_Expr_fvar d tyx) 0)` by
    metis_tac [CL_Expr_WScoped_instantiate1] >>
  drule CL_Cached_inferLamsC_spec >>
  disch_then (qspecl_then [`d`, `fuel`, `bodyx`, `1`,
    `[CL_Expr_fvar d tyx]`, `[tyx]`, `s0`] mp_tac) >>
  simp [CL_instList_single, CL_Triple_CheckCM_run] >>
  simp [CL_Cached_Runs_def, CL_inferLams_atF] >>
  strip_tac >>
  rename1 `CL_inferLams_CheckM (CL_pureFns mode eager env FF) _ _ _ _ _ _ = _` >>
  qspecl_then [`mode`, `eager`, `env`, `d`, `fuel`, `bodyx`, `1`,
    `[CL_Expr_fvar d tyx]`, `[tyx]`, `FF`, `res`] mp_tac CL_inferLams_sound >>
  simp [CL_instList_single, CL_inferLamsWrap_CheckM_def, CL_Except_bind_ok] >>
  disch_then (qx_choose_then `FF1` strip_assume_tac) >>
  rename1 `CL_inferTypeCore mode eager env FF1 _ _ = CL_Except_ok bt` >>
  `CL_Expr_WScoped (d + 1) bt` by metis_tac [CL_inferTypeCore_WScoped] >>
  qpat_x_assum `CL_Expr_forallE _ _ = res` (SUBST_ALL_TAC o SYM) >>
  qexists_tac `CL_Expr_forallE tyx (CL_Expr_abstract1 bt d 0)` >>
  simp [CL_Cached_RelEC_def, CL_Cached_RelC_def,
        CL_Expr_WScoped_def, CL_WScoped_abstract1] >>
  qexists_tac `FF1` >>
  simp [CL_Cached_inferLamTail_atF, CL_Except_bind_ok]
QED

(* Lean: ConLeche.Cached.inferPiTail_atF  Verify_Cached_BinderLoopC.lean:213 *)
Theorem CL_Cached_inferPiTail_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (tyx:CL_Expr) (bodyx:CL_Expr) (lu:CL_Level) (FF:num).
    CL_FueledM_bind ((CL_fueledFns mode eager env).infer (d + 1) (CL_Expr_instantiate1 bodyx (CL_Expr_fvar d tyx) 0)) (\(r:CL_Expr). CL_FueledM_bind (CL_ensureSort_FueledM (CL_fueledFns mode eager env) env (d + 1) r) (\(v:CL_Level). CL_FueledM_pure (CL_Expr_sort (CL_Level_imax lu v))))
      FF =
      CL_Except_bind (CL_inferTypeCore mode eager env FF (d + 1) (CL_Expr_instantiate1 bodyx (CL_Expr_fvar d tyx) 0)) (\(bt:CL_Expr).
      CL_Except_bind (CL_ensureSortCore mode eager env FF (d + 1) bt) (\(v:CL_Level).
      CL_Except_ok (CL_Expr_sort (CL_Level_imax lu v))))
Proof
  simp [CL_FueledM_bind_def, CL_FueledM_pure_def, CL_ensureSort_atF,
        CL_ensureSortCore_def, CL_fueledFns_def]
QED

(* Lean: ConLeche.Cached.inferPisC_tail_sim  Verify_Cached_BinderLoopC.lean:229 *)
Theorem CL_Cached_inferPisC_tail_sim:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (fuel:num) (b:CL_Expr) (fv:CL_Expr) (bodyx:CL_Expr) (tyx:CL_Expr) (u:CL_Level) (lu:CL_Level) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Cached_RelC b bodyx ==>
       u = lu ==>
       CL_Cached_RelC fv (CL_Expr_fvar d tyx) ==>
       CL_Expr_WScoped d tyx ==>
       CL_Expr_WScoped d bodyx ==>
       CL_Cached_SimC mode eager env s0 (CL_Cached_RelEC d)
         (CL_Cached_inferPisI mode (CL_mkFEnv env) eager f F d fuel b 1 [fv] [u])
         (CL_FueledM_bind
            ((CL_fueledFns mode eager env).infer (d + 1) (CL_Expr_instantiate1 bodyx (CL_Expr_fvar d tyx) 0))
            (\(r:CL_Expr).
               CL_FueledM_bind (CL_ensureSort_FueledM (CL_fueledFns mode eager env) env (d + 1) r)
                 (\(v:CL_Level). CL_FueledM_pure (CL_Expr_sort (CL_Level_imax lu v))))))
Proof
  REWRITE_TAC [CL_Cached_RelC_def, CL_Cached_SimC_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `b = bodyx` SUBST_ALL_TAC >>
  qpat_x_assum `fv = CL_Expr_fvar d tyx` SUBST_ALL_TAC >>
  qpat_x_assum `u = lu` SUBST_ALL_TAC >>
  rename1 `CL_Except_ok (res,s1)` >>
  `CL_Expr_WScoped (d + 1)
     (CL_Expr_instantiate1 bodyx (CL_Expr_fvar d tyx) 0)` by
    metis_tac [CL_Expr_WScoped_instantiate1] >>
  drule CL_Cached_inferPisC_spec >>
  disch_then (qspecl_then [`d`, `fuel`, `bodyx`, `1`,
    `[CL_Expr_fvar d tyx]`, `[lu]`, `s0`] mp_tac) >>
  simp [CL_instList_single, CL_Triple_CheckCM_run] >>
  simp [CL_Cached_Runs_def, CL_inferPis_atF] >>
  strip_tac >>
  rename1 `CL_inferPis_CheckM (CL_pureFns mode eager env FF) _ _ _ _ _ _ = _` >>
  qspecl_then [`mode`, `eager`, `env`, `d`, `fuel`, `bodyx`, `1`,
    `[CL_Expr_fvar d tyx]`, `[lu]`, `FF`, `res`] mp_tac CL_inferPis_sound >>
  simp [CL_instList_single, CL_inferPisWrap_CheckM_def, CL_Except_bind_ok,
        GSYM CL_ensureSortCore_def] >>
  disch_then (qx_choose_then `FF1` strip_assume_tac) >>
  rename1 `CL_Expr_sort (CL_Level_imax lu v) = res` >>
  qpat_x_assum `CL_Expr_sort _ = res` (SUBST_ALL_TAC o SYM) >>
  qexists_tac `CL_Expr_sort (CL_Level_imax lu v)` >>
  simp [CL_Cached_RelEC_def, CL_Cached_RelC_def, CL_Expr_WScoped_def] >>
  qexists_tac `FF1` >>
  simp [CL_Cached_inferPiTail_atF, CL_Except_bind_ok]
QED
