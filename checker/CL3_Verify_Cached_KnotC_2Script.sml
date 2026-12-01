Theory CL3_Verify_Cached_KnotC_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_Env CLT3_Cached_CoreC
  CLT3_Kernel_Core CLT_Kernel_CoreDefs CLT_Kernel_ExprOps CLT_Verify_Shift CLT3_Cached_StateC CLT_Verify_EnvWF CL_Kernel_Expr_2
  CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4
  CL3_Verify_Fueled_5 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2
  CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
  CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
  CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8
  CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12
  CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16
  CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Verify_Deep_1 CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4 CL3_Verify_Deep_5 CL3_Verify_Deep_6
  CL3_Verify_Deep_7 CL3_Verify_Deep_8 CL3_Verify_Deep_9 CL3_Verify_Deep_10 CL3_Verify_Deep_11
  CL3_Verify_Deep_12 CL3_Verify_Deep_13 CL3_Verify_Deep_14 CL3_Verify_Deep_15 CL3_Verify_Deep_16
  CL3_Verify_Deep_17 CL3_Verify_Deep_18 CL3_Verify_Deep_19 CL3_Verify_Deep_20 CL3_Verify_Cached_KnotC_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem whnfCore_at_one[local]:
  !mode eager env d i.
    (CL_pureFns mode eager env 1).whnfCore F d i =
    CL_whnfCoreBody_CheckM mode (CL_pureFns mode eager env 0) env F d i
Proof
  rpt gen_tac >>
  mp_tac (Q.SPECL [`mode`, `eager`, `env`, `0`, `d`, `i`, `F`] CL_whnfCore_succ) >>
  simp [CL_whnfCore_def]
QED

(* Lean: ConLeche.Cached.Runs.whnf_easy  Verify_Cached_KnotC.lean:67 *)
Theorem CL_Cached_Runs_whnf_easy:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (i:CL_Expr).
    CL_Cached_whnfEasy i ==> CL_Cached_Runs ((CL_fueledFns mode eager env).whnf d i) i
Proof
  rpt strip_tac >>
  simp [CL_Cached_Runs_def, CL_fueledFns_def] >>
  qexists_tac `1 + 1` >>
  simp [CL_whnf_succ, CL_whnfBody_CheckM_def] >>
  strip_assume_tac CL_whnfLoopFuel_succ >>
  qpat_x_assum `CL_whnfLoopFuel = _` (SUBST1_TAC o REWRITE_RULE [GSYM ADD1]) >>
  Cases_on `i` >> fs [CL_Cached_whnfEasy_def] >>
  simp [Once CL_whnfLoop_CheckM_def, CL_whnfStep_CheckM_def,
        whnfCore_at_one, CL_whnfCoreBody_CheckM_def,
        CL_Except_bind_simps, CL_reduceNat_CheckM_def,
        CL_unfoldDefinition_def, CL_Expr_getAppFn_def]
QED

(* Lean: ConLeche.Cached.CSOK.whnf_hit  Verify_Cached_KnotC.lean:79 *)
Theorem CL_Cached_CSOK_whnf_hit:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState) (d:num) (i:CL_Expr) (r:CL_Expr).
    CL_Cached_CSOK mode eager env s ==>
    FLOOKUP s.whnfC i = SOME r ==>
    CL_Expr_WScoped d i ==>
    CL_Cached_Runs ((CL_fueledFns mode eager env).whnf d i) r
Proof
  rpt strip_tac >>
  fs [CL_Cached_CSOK_def] >>
  simp [CL_Cached_Runs_def, CL_fueledFns_def] >>
  qpat_x_assum `!k v. FLOOKUP s.whnfC k = _ ==> _`
    (qspecl_then [`i`, `r`] mp_tac) >>
  simp [] >> metis_tac [CL_Expr_WScoped_to_wscopedB]
QED

(* Lean: ConLeche.Cached.CSOK.whnf_hit_ws  Verify_Cached_KnotC.lean:88 *)
Theorem CL_Cached_CSOK_whnf_hit_ws:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(s:CL_Cached_CState) (d:num) (i:CL_Expr) (r:CL_Expr).
       CL_Cached_CSOK mode eager env s ==>
       FLOOKUP s.whnfC i = SOME r ==>
       CL_Expr_WScoped d i ==>
       CL_Expr_WScoped d r)
Proof
  rpt strip_tac >>
  drule_all CL_Cached_CSOK_whnf_hit >>
  simp [CL_Cached_Runs_def, CL_fueledFns_def] >>
  metis_tac [CL_whnf_WScoped]
QED

(* Lean: ConLeche.Cached.Runs.whnf_of_body  Verify_Cached_KnotC.lean:99 *)
Theorem CL_Cached_Runs_whnf_of_body:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (i:CL_Expr) (r:CL_Expr).
    CL_Cached_Runs (CL_whnfBody_FueledM (CL_fueledFns mode eager env) env d i) r ==>
    CL_Cached_Runs ((CL_fueledFns mode eager env).whnf d i) r
Proof
  rw [CL_Cached_Runs_def, CL_fueledFns_def, CL_whnfBody_atF] >>
  qexists_tac `FF + 1` >> simp [CL_whnf_succ]
QED

Theorem whnf_run_all_depths[local]:
  !mode eager env d i r.
    CL_EnvWF env ==> CL_Expr_WScoped d i ==>
    CL_Cached_Runs ((CL_fueledFns mode eager env).whnf d i) r ==>
    ?fuel. !dd. CL_Expr_wscopedB dd i ==>
                CL_whnf mode eager env fuel dd i = CL_Except_ok r
Proof
  rw [CL_Cached_Runs_def, CL_fueledFns_def] >>
  qexists_tac `FF` >> rpt strip_tac >>
  `CL_Expr_wscopedB d i` by metis_tac [CL_Expr_WScoped_to_wscopedB] >>
  mp_tac (Q.SPECL [`mode`, `eager`, `env`] CL_whnf_depth_inv) >>
  simp [] >> disch_then (qspecl_then [`FF`, `dd`, `d`, `i`] mp_tac) >>
  simp []
QED

(* Lean: ConLeche.Cached.CSOK.whnf_insert  Verify_Cached_KnotC.lean:109 *)
Theorem CL_Cached_CSOK_whnf_insert:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(s:CL_Cached_CState) (d:num) (i:CL_Expr) (r:CL_Expr).
       CL_Cached_CSOK mode eager env s ==>
       CL_Expr_WScoped d i ==>
       CL_Cached_Runs (CL_whnfBody_FueledM (CL_fueledFns mode eager env) env d i) r ==>
       CL_Cached_CSOK mode eager env
         (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := (s.whnfC |+ (i, r)) ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := s.lsimpC ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := s.instC ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState))
Proof
  rpt strip_tac >>
  `CL_Cached_Runs ((CL_fueledFns mode eager env).whnf d i) r`
    by metis_tac [CL_Cached_Runs_whnf_of_body] >>
  drule_all_then strip_assume_tac whnf_run_all_depths >>
  fs [CL_Cached_CSOK_def] >>
  rw [FLOOKUP_UPDATE] >> metis_tac []
QED
