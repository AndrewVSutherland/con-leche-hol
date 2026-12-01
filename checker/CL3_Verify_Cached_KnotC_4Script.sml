Theory CL3_Verify_Cached_KnotC_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_Env CLT_Kernel_ExprOps CLT_Verify_Shift
  CLT3_Cached_StateC CLT_Verify_EnvWF CL_Kernel_Expr_2 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Shift_1 CL3_Verify_Shift_2
  CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_SimC_1
  CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3
  CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7
  CL3_Verify_Cached_Grind_8 CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2 CL3_Verify_InferLeaves_3
  CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6 CL3_Verify_InferLeaves_7
  CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_Deep_1 CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4
  CL3_Verify_Deep_5 CL3_Verify_Deep_6 CL3_Verify_Deep_7 CL3_Verify_Deep_8 CL3_Verify_Deep_9 CL3_Verify_Deep_10
  CL3_Verify_Deep_11 CL3_Verify_Deep_12 CL3_Verify_Deep_13 CL3_Verify_Deep_14 CL3_Verify_Deep_15
  CL3_Verify_Deep_16 CL3_Verify_Deep_17 CL3_Verify_Deep_18 CL3_Verify_Deep_19 CL3_Verify_Deep_20
  CL3_Verify_Cached_KnotC_1 CL3_Verify_Cached_KnotC_2 CL3_Verify_Cached_KnotC_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.CSOK.infer_hit  Verify_Cached_KnotC.lean:136 *)
Theorem CL_Cached_CSOK_infer_hit:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState) (d:num) (i:CL_Expr) (r:CL_Expr).
    CL_Cached_CSOK mode eager env s ==>
    FLOOKUP s.inferC i = SOME r ==>
    CL_Expr_WScoped d i ==>
    CL_Cached_Runs ((CL_fueledFns mode eager env).infer d i) r
Proof
  rw [CL_Cached_Runs_def, CL_fueledFns_def] >>
  drule CL_Expr_WScoped_to_wscopedB >> strip_tac >>
  qpat_x_assum `CL_Cached_CSOK _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Cached_CSOK_def]) >>
  qpat_x_assum `!k v. FLOOKUP s.inferC k = SOME v ==> _`
    (qspecl_then [`i`, `r`] mp_tac) >>
  simp [] >> metis_tac []
QED

(* Lean: ConLeche.Cached.CSOK.infer_hit_ws  Verify_Cached_KnotC.lean:145 *)
Theorem CL_Cached_CSOK_infer_hit_ws:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(s:CL_Cached_CState) (d:num) (i:CL_Expr) (r:CL_Expr).
       CL_Cached_CSOK mode eager env s ==>
       FLOOKUP s.inferC i = SOME r ==>
       CL_Expr_WScoped d i ==>
       CL_Expr_WScoped d r)
Proof
  rpt strip_tac >>
  drule_all CL_Cached_CSOK_infer_hit >>
  simp [CL_Cached_Runs_def, CL_fueledFns_def] >>
  metis_tac [CL_inferTypeCore_WScoped]
QED

(* Lean: ConLeche.Cached.Runs.infer_of_body  Verify_Cached_KnotC.lean:156 *)
Theorem CL_Cached_Runs_infer_of_body:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (i:CL_Expr) (r:CL_Expr).
    CL_Cached_Runs (CL_inferBody_FueledM (CL_fueledFns mode eager env) env d i) r ==>
    CL_Cached_Runs ((CL_fueledFns mode eager env).infer d i) r
Proof
  rw [CL_Cached_Runs_def, CL_fueledFns_def, CL_inferBody_atF] >>
  qexists_tac `FF + 1` >> simp [CL_inferTypeCore_succ]
QED

(* Lean: ConLeche.Cached.CSOK.infer_insert  Verify_Cached_KnotC.lean:166 *)
Theorem CL_Cached_CSOK_infer_insert:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(s:CL_Cached_CState) (d:num) (i:CL_Expr) (r:CL_Expr).
       CL_Cached_CSOK mode eager env s ==>
       CL_Expr_WScoped d i ==>
       CL_Cached_Runs (CL_inferBody_FueledM (CL_fueledFns mode eager env) env d i) r ==>
       CL_Cached_CSOK mode eager env
         (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := (s.inferC |+ (i, r)) ; inferIOC := s.inferIOC ; defeqC := s.defeqC ; lsimpC := s.lsimpC ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := s.instC ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState))
Proof
  rpt strip_tac >>
  drule CL_Cached_Runs_infer_of_body >>
  simp [CL_Cached_Runs_def, CL_fueledFns_def] >> strip_tac >>
  drule CL_Expr_WScoped_to_wscopedB >> strip_tac >>
  qpat_x_assum `CL_Cached_CSOK _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Cached_CSOK_def]) >>
  simp [CL_Cached_CSOK_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  rpt gen_tac >> simp [FLOOKUP_UPDATE] >> IF_CASES_TAC >> strip_tac >> gvs []
  >- (qexists_tac `FF` >> metis_tac [CL_inferTypeCore_depth_inv]) >>
  metis_tac []
QED
