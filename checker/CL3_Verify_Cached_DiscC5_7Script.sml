Theory CL3_Verify_Cached_DiscC5_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Cached_CoreC CLT3_Kernel_Error CLT_Kernel_Level CLT3_Cached_StateC CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT3_Kernel_Core CLT_Kernel_Env CL_Kernel_Expr_2 CLT_Verify_Shift CL_Verify_InferLemmas_2 CLT_Kernel_CoreDefs
  CLT_Verify_EnvWF CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4
  CL3_Verify_Cached_SimCEff_5 CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_8
  CL3_Verify_Cached_SimCEff_9 CL3_Verify_Cached_SimCEff_10 CL3_Verify_Cached_SimCEff_11
  CL3_Verify_Cached_SimCEff_12 CL3_Verify_Cached_SimCEff_13 CL3_Verify_Cached_SimCEff_14
  CL3_Verify_Cached_SimCEff_15 CL3_Verify_Cached_SimCEff_16 CL3_Verify_Cached_SimCEff_17
  CL3_Verify_Cached_SimCEff_18 CL3_Verify_Cached_SimCEff_19 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4
  CL3_Verify_Cached_DiscC1_5 CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7 CL3_Verify_Cached_DiscC1_8
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Kernel_CoreDefs_1 CL3_Verify_Cached_DiscC5_1
  CL3_Verify_Cached_DiscC5_2 CL3_Verify_Cached_DiscC5_3 CL3_Verify_Cached_DiscC5_4 CL3_Verify_Cached_DiscC5_5
  CL3_Verify_Cached_DiscC5_6 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: added instances of ConLeche.Cached.quickDefEq_self *)
Theorem CL_Cached_quickDefEq_self_FueledM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr).
       a = b ==> CL_quickDefEq_FueledM mode r d a b = CL_FueledM_pure (SOME T))
Proof
  simp [CL_quickDefEq_FueledM_def]
QED

Theorem CL_Cached_quickDefEq_self_PairM:
  !(mode:CL_CheckMode) (r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr). a = b ==> CL_quickDefEq_PairM mode r d a b = CL_PairM_pure (SOME T))
Proof
  simp [CL_quickDefEq_PairM_def]
QED

Theorem runs_bind_value_local:
  CL_Cached_Runs m a ==>
  CL_Cached_Runs (CL_FueledM_bind m (\x. CL_FueledM_pure (k x))) (k a)
Proof
  rw [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_FueledM_pure_def,
      CL_Except_bind_ok] >> metis_tac []
QED

Theorem pred_scoped_local:
  CL_Expr_WScoped d e /\ CL_Expr_natPredQ e = SOME x ==> CL_Expr_WScoped d x
Proof
  metis_tac [CL_Cached_wscoped_natPredQ, CL_Cached_OptWS_some_eq]
QED

val run_rule = SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_def];

(* Lean: ConLeche.Cached.quickDefEqC_spec  Verify_Cached_DiscC5.lean:360 *)
Theorem CL_Cached_quickDefEqC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_quickDefEqI mode (CL_mkFEnv env) eager f d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool option) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_quickDefEq_FueledM mode (CL_fueledFns mode eager env) d a b) v))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  simp [CL_Triple_CheckCM_def, Once CL_Cached_quickDefEqI_def,
        CL_quickDefEq_FueledM_def] >>
  Cases_on `a = b` >> simp [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  Cases_on `a` >> Cases_on `b` >>
  gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq, CL_Expr_WScoped_def] >>
  rpt gen_tac >> strip_tac >>
  gvs [CL_StateT_bind_ok, CL_StateT_pure_apply] >-
   (drule_all (run_rule CL_Cached_isEquivLM_spec) >> strip_tac >> gvs [] >>
    drule_all (run_rule CL_Cached_liftFueled_spec) >> strip_tac >>
    asm_simp_tac (srw_ss()) [] >> irule runs_bind_value_local >> simp []) >>
  drule_all (run_rule CL_Cached_defeqBindersC_spec) >> strip_tac >>
  asm_simp_tac (srw_ss()) [] >> irule runs_bind_value_local >> simp []
QED

(* Lean: ConLeche.Cached.defeqOffsetC_spec  Verify_Cached_DiscC5.lean:372 *)
Theorem CL_Cached_defeqOffsetC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_defeqOffsetI mode (CL_mkFEnv env) eager f d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool option) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_defeqOffset_FueledM (CL_fueledFns mode eager env) d a b) v))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  simp [CL_Triple_CheckCM_def, Once CL_Cached_defeqOffsetI_def, CL_defeqOffset_FueledM_def] >>
  Cases_on `CL_Expr_isNatZero a /\ CL_Expr_isNatZero b` >>
  gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  Cases_on `CL_Expr_isLit a /\ CL_Expr_isLit b` >>
  gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  Cases_on `CL_Expr_natPredQ a` >> Cases_on `CL_Expr_natPredQ b` >>
  gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq, CL_StateT_bind_ok] >>
  rpt strip_tac >> gvs [] >>
  imp_res_tac pred_scoped_local >>
  drule_all (run_rule CL_Cached_SSimC_defeq_spec) >> strip_tac >>
  asm_simp_tac (srw_ss()) [] >> irule runs_bind_value_local >> simp []
QED

(* Lean: ConLeche.Cached.tryUnfoldProjAppC_spec  Verify_Cached_DiscC5.lean:381 *)
Theorem CL_Cached_tryUnfoldProjAppC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (e:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d e ==>
       CL_Triple_CheckCM (CL_Cached_tryUnfoldProjAppI mode (CL_mkFEnv env) eager f d e)
         (\(s:CL_Cached_CState). s = s0)
         (\(oo:CL_Expr option) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_tryUnfoldProjApp_FueledM (CL_fueledFns mode eager env) d e) oo /\
            CL_Cached_OptWS d oo))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  simp [CL_Triple_CheckCM_def, Once CL_Cached_tryUnfoldProjAppI_def,
        CL_tryUnfoldProjApp_FueledM_def] >>
  Cases_on `CL_Expr_headIsProj e` >>
  gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq, CL_Cached_OptWS_def] >>
  simp [CL_StateT_bind_ok] >> rpt strip_tac >>
  drule_all (run_rule CL_Cached_SSimC_whnfCore_spec) >> strip_tac >>
  rename1 `CL_Cached_whnfCoreI _ _ _ _ F d e _ = CL_Except_ok (out, mid)` >>
  Cases_on `out = e` >> gvs [CL_StateT_pure_apply, CL_Cached_OptWS_def] >>
  qpat_x_assum `CL_Cached_Runs _ _` mp_tac >>
  simp [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_FueledM_pure_def, CL_Except_bind_ok] >>
  metis_tac []
QED

(* Lean: ConLeche.Cached.deltaQuickC_spec  Verify_Cached_DiscC5.lean:390 *)
Theorem CL_Cached_deltaQuickC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_deltaQuickI mode (CL_mkFEnv env) eager f d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_DeltaStep) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_deltaQuick_FueledM mode (CL_fueledFns mode eager env) d a b) v /\
            CL_Cached_StepPairWS d v))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  simp [CL_Triple_CheckCM_def, Once CL_Cached_deltaQuickI_def, CL_deltaQuick_FueledM_def,
        CL_StateT_bind_ok] >> rpt strip_tac >>
  drule_all (run_rule CL_Cached_quickDefEqC_spec) >> strip_tac >>
  rename1 `CL_Cached_quickDefEqI _ _ _ _ d a b _ = CL_Except_ok (out, mid)` >>
  namedCases_on `out` ["", "isEq"] >> TRY (Cases_on `isEq:bool`) >>
  gvs [CL_StateT_pure_apply, CL_Cached_StepPairWS_def] >>
  qpat_x_assum `CL_Cached_Runs _ _` mp_tac >>
  simp [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_FueledM_pure_def, CL_Except_bind_ok] >>
  strip_tac >>
  qpat_x_assum `CL_quickDefEq_FueledM _ _ _ _ _ _ = CL_Except_ok _`
    (fn h => EXISTS_TAC (rand (lhs (concl h))) >>
             EXISTS_TAC (rand (rhs (concl h))) >> simp [h])
QED

(* These computations share a fuel witness by monotonicity. *)
Theorem fueled_components_ok_local:
  (!c d e. CL_FueledM_ok ((CL_fueledFns mode eager env).whnfCore c d e)) /\
  (!d e. CL_FueledM_ok ((CL_fueledFns mode eager env).infer d e)) /\
  (!d a b. CL_FueledM_ok ((CL_fueledFns mode eager env).defeq d a b))
Proof
  rw [CL_fueledFns_def, CL_FueledM_ok_def] >>
  metis_tac [CL_whnfCore_mono, CL_inferTypeCore_mono, CL_isDefEqCore_mono]
QED

Theorem fueled_ok_cond_local:
  CL_FueledM_ok (if p then a else b) <=>
  (p ==> CL_FueledM_ok a) /\ (~p ==> CL_FueledM_ok b)
Proof
  Cases_on `p` >> simp []
QED

val ok_atoms = CONJUNCTS fueled_components_ok_local @
  [CL_FueledM_ok_pure, CL_FueledM_ok_throw];
fun closed tac = tac >> NO_TAC;

fun solve_ok extras =
  rpt (FIRST [closed (simp (extras @ ok_atoms)),
              irule CL_FueledM_ok_bind >> conj_tac,
              gen_tac, CHANGED_TAC (simp [fueled_ok_cond_local]),
              disch_tac, conj_tac, BasicProvers.TOP_CASE_TAC, FIRST_ASSUM MATCH_ACCEPT_TAC]);

Theorem fueled_lift_ok_local:
  CL_FueledM_ok (CL_liftFueled_FueledM msg x)
Proof
  Cases_on `x` >> simp (CL_liftFueled_FueledM_def :: ok_atoms)
QED

Theorem fueled_binders_inner_ok_local:
  CL_FueledM_ok
    (CL_defeqBindersInner_FueledM mode (CL_fueledFns mode eager env) lam d a b)
Proof
  simp [CL_defeqBindersInner_FueledM_def] >> solve_ok []
QED

Theorem fueled_domain_ok_local:
  CL_FueledM_ok (CL_defeqDomain_FueledM (CL_fueledFns mode eager env) d fs a b c)
Proof
  simp [CL_defeqDomain_FueledM_def] >> solve_ok []
QED

Theorem fueled_binders_ok_local:
  !n d fs a b c e.
    CL_FueledM_ok (CL_defeqBinders_FueledM mode (CL_fueledFns mode eager env) lam n d fs a b c e)
Proof
  Induct >> rpt gen_tac >> simp [Once CL_defeqBinders_FueledM_def] >>
  solve_ok [fueled_domain_ok_local, fueled_binders_inner_ok_local]
QED

Theorem fueled_quick_ok_local:
  CL_FueledM_ok (CL_quickDefEq_FueledM mode (CL_fueledFns mode eager env) d a b)
Proof
  simp [CL_quickDefEq_FueledM_def] >> Cases_on `a = b` >> simp ok_atoms >>
  Cases_on `a` >> Cases_on `b` >> simp ok_atoms >>
  solve_ok [fueled_lift_ok_local, fueled_binders_ok_local]
QED

Theorem fueled_delta_ok_local:
  CL_FueledM_ok (CL_deltaQuick_FueledM mode (CL_fueledFns mode eager env) d a b)
Proof
  simp [CL_deltaQuick_FueledM_def] >> solve_ok [fueled_quick_ok_local]
QED

Theorem fueled_proj_ok_local:
  CL_FueledM_ok (CL_tryUnfoldProjApp_FueledM (CL_fueledFns mode eager env) d a)
Proof
  simp [CL_tryUnfoldProjApp_FueledM_def] >> solve_ok []
QED

Theorem fueled_defeq_list_ok_local:
  !xs ys. CL_FueledM_ok (CL_defEqList_FueledM (CL_fueledFns mode eager env) env d xs ys)
Proof
  Induct >> Cases_on `ys` >> simp [CL_defEqList_FueledM_def] >> solve_ok []
QED

Theorem fueled_spine_ok_local:
  CL_FueledM_ok (CL_defeqSpine_FueledM (CL_fueledFns mode eager env) env d a b)
Proof
  simp [CL_defeqSpine_FueledM_def] >> solve_ok [fueled_defeq_list_ok_local]
QED

Theorem fueled_pure_bind_local:
  CL_FueledM_bind (CL_FueledM_pure x) k = k x
Proof
  simp [FUN_EQ_THM, CL_FueledM_bind_def, CL_FueledM_pure_def, CL_Except_bind_simps]
QED

Theorem runs_bind_at_local:
  CL_Cached_Runs m x ==>
  CL_FueledM_ok m /\ CL_FueledM_ok (k x) /\ CL_Cached_Runs (k x) y ==>
  CL_Cached_Runs (CL_FueledM_bind m k) y
Proof
  rw [CL_Cached_Runs_def, CL_FueledM_ok_def, CL_FueledM_bind_def, CL_Except_bind_ok] >>
  rename1 `m f1 = CL_Except_ok x` >> rename1 `k x f2 = CL_Except_ok y` >>
  qexists_tac `MAX f1 f2` >> qexists_tac `x` >>
  metis_tac [MAX_LE, LESS_EQ_REFL]
QED

val lazy_ok = [fueled_proj_ok_local, fueled_delta_ok_local, fueled_spine_ok_local];
val lazy_simps = [CL_StateT_bind_pure, CL_StateT_pure_apply, fueled_pure_bind_local,
                 CL_Cached_Runs_pure_eq, CL_Cached_StepPairWS_def, CL_Cached_OptWS_def];

Theorem scoped_unfold_local:
  CL_EnvWF env /\ CL_unfoldDefinition env e = SOME e2 /\ CL_Expr_WScoped d e ==>
  CL_Expr_WScoped d e2
Proof
  metis_tac [CL_unfoldDefinition_WScoped]
QED

Theorem scoped_unfold_sym_local:
  CL_EnvWF env /\ SOME e2 = CL_unfoldDefinition env e /\ CL_Expr_WScoped d e ==>
  CL_Expr_WScoped d e2
Proof
  metis_tac [scoped_unfold_local]
QED

(* Match the successful run first, so multiple runs of the same helper
   are consumed only when their particular input state is known good. *)
fun run_first spec =
  let
    val th = SPEC_ALL (SIMP_RULE bool_ss [GSYM RIGHT_FORALL_IMP_THM] (run_rule spec))
    val (premises,_) = strip_imp (concl th)
    val post = List.foldl (fn (p,t) => MP t (ASSUME p)) th premises
  in
    GEN_ALL (DISCH (List.last premises) (List.foldr (fn (p,t) => DISCH p t) post (Lib.butlast premises)))
  end;

fun consume_run_after pre spec =
  let val rule = run_first spec in
    first_x_assum (fn h => pre >> drule_all (MATCH_MP rule h) >> strip_tac)
  end;

val consume_run = consume_run_after ALL_TAC;

fun split_run_if_case (asl,w) =
  let
    fun isbranch t =
      let val m = rator (lhs t)
      in boolSyntax.is_cond m orelse TypeBase.is_case m end
      handle HOL_ERR _ => false
    val t = List.find isbranch asl
  in
    case t of
        NONE => NO_TAC (asl,w)
      | SOME q => (UNDISCH_TAC q >> (if boolSyntax.is_cond (rator (lhs q)) then IF_CASES_TAC else BasicProvers.TOP_CASE_TAC) >>
                   simp lazy_simps >> strip_tac) (asl,w)
  end;

fun runs_step (asl,w) =
  FIRST (map (fn h => fn g => match_mp_tac (MATCH_MP runs_bind_at_local (ASSUME h)) g) asl)
    (asl,w);

fun on_head name tac (g as (_,w)) =
  if #Name (dest_thy_const (fst (strip_comb w))) = name then tac g else NO_TAC g;

val rewrite_unfold_run = first_assum (fn h =>
  let val tm = concl h
  in
    if #Name (dest_thy_const (fst (strip_comb (rhs tm)))) = "CL_unfoldDefinition" then
      CHANGED_TAC (REWRITE_TAC [SYM h])
    else NO_TAC
  end);

val lazy_run_step = FIRST [
  qpat_x_assum `CL_StateT_bind _ _ _ = CL_Except_ok _`
    (strip_assume_tac o ONCE_REWRITE_RULE [CL_StateT_bind_ok]),
  consume_run CL_Cached_tryUnfoldProjAppC_spec,
  consume_run CL_Cached_deltaQuickC_spec,
  consume_run_after (TRY (imp_res_tac scoped_unfold_local) >> TRY (imp_res_tac scoped_unfold_sym_local))
    CL_Cached_SSimC_whnfCore_spec,
  consume_run CL_Cached_defeqSpineC_spec,
  consume_run CL_Cached_unfoldDefinitionC_spec,
  split_run_if_case,
  FIRST_ASSUM ACCEPT_TAC,
  on_head "CL_FueledM_ok" (closed (solve_ok lazy_ok)),
  runs_step,
  rewrite_unfold_run,
  conj_tac];

(* Walk one cached bind or branch at a time before composing fueled runs. *)
val do_lazy_run = gvs lazy_simps >> rpt (lazy_run_step >> gvs lazy_simps);

(* Lean: ConLeche.Cached.lazyDeltaStepC_spec  Verify_Cached_DiscC5.lean:400 *)
Theorem CL_Cached_lazyDeltaStepC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    CL_EnvWF env ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_lazyDeltaStepI mode (CL_mkFEnv env) eager f d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_DeltaStep) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_lazyDeltaStep_FueledM mode (CL_fueledFns mode eager env) env d a b) v /\
            CL_Cached_StepPairWS d v))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  simp [CL_Triple_CheckCM_def, Once CL_Cached_lazyDeltaStepI_def, CL_lazyDeltaStep_FueledM_def,
    CL_StateT_bind_pure, CL_Cached_unfoldableHeadC_eq, CL_Cached_headHintC_eq, CL_Cached_sameConstHeadsC_eq] >>
  Cases_on `CL_unfoldableHead env a` >> Cases_on `CL_unfoldableHead env b` >>
  simp [] >> rpt gen_tac >> disch_tac >> do_lazy_run
QED
