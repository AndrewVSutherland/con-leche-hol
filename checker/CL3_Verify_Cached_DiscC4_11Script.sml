Theory CL3_Verify_Cached_DiscC4_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Cached_CoreC CLT3_Kernel_Env CLT_Kernel_Env
  CLT_Kernel_ExprOps CLT_Verify_Shift CLT3_Cached_StateC CLT_Verify_EnvWF CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3
  CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7
  CL3_Verify_Cached_Grind_8 CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Kernel_TypeChecker_1
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18
  CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Verify_Cached_DiscC4_1 CL3_Verify_Cached_DiscC4_2
  CL3_Verify_Cached_DiscC4_3 CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6 CL3_Verify_Cached_DiscC4_7
  CL3_Verify_Cached_DiscC4_9 CL3_Verify_Cached_DiscC4_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.Runs.whnfCore_easy  Verify_Cached_DiscC4.lean:436 *)
Theorem CL_Cached_Runs_whnfCore_easy:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (i:CL_Expr).
    CL_Cached_whnfCoreEasy i ==> CL_Cached_Runs ((CL_fueledFns mode eager env).whnfCore c d i) i
Proof
  rpt gen_tac >> disch_tac >>
  simp [CL_Cached_Runs_def, CL_fueledFns_def] >> qexists_tac `SUC 0` >>
  REWRITE_TAC [ONE, CL_whnfCore_def, CL_pureFns_def] >>
  ONCE_REWRITE_TAC [CL_coreKnot_CheckM_def] >>
  Cases_on `i` >> fs [CL_Cached_whnfCoreEasy_def, CL_whnfCoreBody_CheckM_def]
QED

(* Lean: ConLeche.Cached.CSOK.whnfCore_hit  Verify_Cached_DiscC4.lean:443 *)
Theorem CL_Cached_CSOK_whnfCore_hit:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState) (d:num) (i:CL_Expr) (r:CL_Expr).
    CL_Cached_CSOK mode eager env s ==>
    FLOOKUP s.whnfCoreC i = SOME r ==>
    CL_Expr_WScoped d i ==>
    CL_Cached_Runs ((CL_fueledFns mode eager env).whnfCore F d i) r
Proof
  rpt strip_tac >>
  drule CL_Expr_WScoped_to_wscopedB >> strip_tac >>
  qpat_x_assum `CL_Cached_CSOK _ _ _ _`
    (mp_tac o (fn th => List.nth (CONJUNCTS th, 3)) o
     REWRITE_RULE [CL_Cached_CSOK_def]) >>
  disch_then (qspecl_then [`i`, `r`] mp_tac) >>
  simp [CL_Cached_Runs_def, CL_fueledFns_def] >> metis_tac []
QED

(* Lean: ConLeche.Cached.CSOK.whnfCore_hit_ws  Verify_Cached_DiscC4.lean:452 *)
Theorem CL_Cached_CSOK_whnfCore_hit_ws:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(s:CL_Cached_CState) (d:num) (i:CL_Expr) (r:CL_Expr).
       CL_Cached_CSOK mode eager env s ==>
       FLOOKUP s.whnfCoreC i = SOME r ==>
       CL_Expr_WScoped d i ==>
       CL_Expr_WScoped d r)
Proof
  rpt strip_tac >>
  drule_all CL_Cached_CSOK_whnfCore_hit >>
  simp [CL_Cached_Runs_def, CL_fueledFns_def] >>
  metis_tac [CL_whnfCore_WScoped]
QED

(* Lean: ConLeche.Cached.CSOK.whnfCoreCheap_hit  Verify_Cached_DiscC4.lean:463 *)
Theorem CL_Cached_CSOK_whnfCoreCheap_hit:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState) (d:num) (i:CL_Expr) (r:CL_Expr).
    CL_Cached_CSOK mode eager env s ==>
    FLOOKUP s.whnfCoreCheapC i = SOME r ==>
    CL_Expr_WScoped d i ==>
    CL_Cached_Runs ((CL_fueledFns mode eager env).whnfCore T d i) r
Proof
  rpt strip_tac >>
  drule CL_Expr_WScoped_to_wscopedB >> strip_tac >>
  qpat_x_assum `CL_Cached_CSOK _ _ _ _`
    (mp_tac o (fn th => List.nth (CONJUNCTS th, 4)) o
     REWRITE_RULE [CL_Cached_CSOK_def]) >>
  disch_then (qspecl_then [`i`, `r`] mp_tac) >>
  simp [CL_Cached_Runs_def, CL_fueledFns_def] >> metis_tac []
QED

(* Lean: ConLeche.Cached.CSOK.whnfCoreCheap_hit_ws  Verify_Cached_DiscC4.lean:472 *)
Theorem CL_Cached_CSOK_whnfCoreCheap_hit_ws:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(s:CL_Cached_CState) (d:num) (i:CL_Expr) (r:CL_Expr).
       CL_Cached_CSOK mode eager env s ==>
       FLOOKUP s.whnfCoreCheapC i = SOME r ==>
       CL_Expr_WScoped d i ==>
       CL_Expr_WScoped d r)
Proof
  rpt strip_tac >>
  drule_all CL_Cached_CSOK_whnfCoreCheap_hit >>
  simp [CL_Cached_Runs_def, CL_fueledFns_def] >>
  metis_tac [CL_whnfCore_WScoped]
QED
