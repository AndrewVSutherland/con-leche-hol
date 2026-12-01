Theory CL3_Verify_Cached_KnotC_6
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
  CL3_Verify_Cached_Grind_8 CL3_Verify_InferIOLeaves_1 CL3_Verify_InferIOLeaves_2 CL3_Verify_Knot_1
  CL3_Verify_Knot_2 CL3_Verify_Deep_1 CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4 CL3_Verify_Deep_5
  CL3_Verify_Deep_6 CL3_Verify_Deep_7 CL3_Verify_Deep_8 CL3_Verify_Deep_9 CL3_Verify_Deep_10 CL3_Verify_Deep_11
  CL3_Verify_Deep_12 CL3_Verify_Deep_13 CL3_Verify_Deep_14 CL3_Verify_Deep_15 CL3_Verify_Deep_16
  CL3_Verify_Deep_17 CL3_Verify_Deep_18 CL3_Verify_Deep_19 CL3_Verify_Deep_20 CL3_Verify_Cached_KnotC_1
  CL3_Verify_Cached_KnotC_2 CL3_Verify_Cached_KnotC_3 CL3_Verify_Cached_KnotC_4 CL3_Verify_Cached_KnotC_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.CSOK.inferIO_hit  Verify_Cached_KnotC.lean:194 *)
Theorem CL_Cached_CSOK_inferIO_hit:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState) (d:num) (i:CL_Expr) (r:CL_Expr).
    CL_Cached_CSOK mode eager env s ==>
    FLOOKUP s.inferIOC i = SOME r ==>
    CL_Expr_WScoped d i ==>
    CL_Cached_Runs ((CL_fueledFns mode eager env).inferIO d i) r
Proof
  rw [CL_Cached_CSOK_def, CL_Cached_Runs_def, CL_fueledFns_def] >>
  metis_tac [CL_Expr_WScoped_to_wscopedB]
QED

(* Lean: ConLeche.Cached.CSOK.inferIO_hit_ws  Verify_Cached_KnotC.lean:203 *)
Theorem CL_Cached_CSOK_inferIO_hit_ws:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(s:CL_Cached_CState) (d:num) (i:CL_Expr) (r:CL_Expr).
       CL_Cached_CSOK mode eager env s ==>
       FLOOKUP s.inferIOC i = SOME r ==>
       CL_Expr_WScoped d i ==>
       CL_Expr_WScoped d r)
Proof
  rw [] >>
  drule_all CL_Cached_CSOK_inferIO_hit >>
  simp [CL_Cached_Runs_def, CL_fueledFns_def] >>
  metis_tac [CL_inferTypeIO_WScoped]
QED

(* Lean: ConLeche.Cached.Runs.inferIO_of_body  Verify_Cached_KnotC.lean:214 *)
Theorem CL_Cached_Runs_inferIO_of_body:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (i:CL_Expr) (r:CL_Expr).
    CL_Cached_Runs
      (CL_inferBodyIO_FueledM (CL_CoreFns_ioView_FueledM (CL_fueledFns mode eager env)) env d i)
      r ==>
    CL_Cached_Runs ((CL_fueledFns mode eager env).inferIO d i) r
Proof
  rw [CL_Cached_Runs_def, CL_inferBodyIO_atF, CL_fueledFns_def] >>
  qexists_tac ‘FF + 1’ >>
  simp [CL_inferTypeIO_succ]
QED

(* Lean: ConLeche.Cached.CSOK.inferIO_insert  Verify_Cached_KnotC.lean:225 *)
Theorem CL_Cached_CSOK_inferIO_insert:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(s:CL_Cached_CState) (d:num) (i:CL_Expr) (r:CL_Expr).
       CL_Cached_CSOK mode eager env s ==>
       CL_Expr_WScoped d i ==>
       CL_Cached_Runs
         (CL_inferBodyIO_FueledM (CL_CoreFns_ioView_FueledM (CL_fueledFns mode eager env)) env d i)
         r ==>
       CL_Cached_CSOK mode eager env
         (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := (s.inferIOC |+ (i, r)) ; defeqC := s.defeqC ; lsimpC := s.lsimpC ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := s.instC ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState))
Proof
  rpt strip_tac >>
  drule CL_Cached_Runs_inferIO_of_body >>
  simp [CL_Cached_Runs_def, CL_fueledFns_def] >> strip_tac >>
  ‘?f. !d'. CL_Expr_wscopedB d' i ==>
         CL_inferTypeIO mode eager env f d' i = CL_Except_ok r’ by
    (qexists_tac ‘FF’ >> metis_tac [CL_inferTypeIO_depth_inv, CL_Expr_WScoped_to_wscopedB]) >>
  fs [CL_Cached_CSOK_def] >>
  simp [CL_Cached_CSOK_def, FLOOKUP_UPDATE] >>
  rpt strip_tac >>
  Cases_on ‘k = i’ >> fs [] >> metis_tac []
QED
