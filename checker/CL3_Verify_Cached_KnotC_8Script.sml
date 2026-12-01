Theory CL3_Verify_Cached_KnotC_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CoreC CLT3_Cached_StateC CLT3_Kernel_Env
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Kernel_FEnv CL_T3Triple CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CLT3_Kernel_Error CLT_Kernel_ExprOps CL_Kernel_Expr_2
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2
  CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5 CL3_Verify_Cached_DiscC1_6
  CL3_Verify_Cached_DiscC1_7 CL3_Verify_Cached_DiscC1_8 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2
  CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2
  CL3_Verify_Deep_1 CL3_Verify_Deep_2 CL3_Verify_Deep_3 CL3_Verify_Deep_4 CL3_Verify_Deep_5 CL3_Verify_Deep_6
  CL3_Verify_Deep_7 CL3_Verify_Deep_8 CL3_Verify_Deep_9 CL3_Verify_Deep_10 CL3_Verify_Deep_11
  CL3_Verify_Deep_12 CL3_Verify_Deep_13 CL3_Verify_Deep_14 CL3_Verify_Deep_15 CL3_Verify_Deep_16
  CL3_Verify_Deep_17 CL3_Verify_Deep_18 CL3_Verify_Deep_19 CL3_Verify_Deep_20 CL3_Verify_Cached_KnotC_1
  CL3_Verify_Cached_KnotC_2 CL3_Verify_Cached_KnotC_3 CL3_Verify_Cached_KnotC_4 CL3_Verify_Cached_KnotC_5
  CL3_Verify_Cached_KnotC_6 CL3_Verify_Cached_KnotC_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.CSOK.defeq_hit  Verify_Cached_KnotC.lean:250 *)
Theorem CL_Cached_CSOK_defeq_hit:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s:CL_Cached_CState) (d:num) (a:CL_Expr) (b:CL_Expr) (r:bool).
    CL_Cached_CSOK mode eager env s ==>
    FLOOKUP s.defeqC (a, b) = SOME r ==>
    CL_Expr_WScoped d a ==>
    CL_Expr_WScoped d b ==>
    CL_Cached_Runs ((CL_fueledFns mode eager env).defeq d a b) r
Proof
  rw [CL_Cached_CSOK_def, CL_Cached_Runs_def, CL_fueledFns_def] >>
  metis_tac [CL_Expr_WScoped_to_wscopedB]
QED

(* Lean: ConLeche.Cached.Runs.defeq_of_body  Verify_Cached_KnotC.lean:260 *)
Theorem CL_Cached_Runs_defeq_of_body:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (a:CL_Expr) (b:CL_Expr) (r:bool).
    CL_Cached_Runs (CL_defeqBody_FueledM mode eager (CL_fueledFns mode eager env) env d a b) r ==>
    CL_Cached_Runs ((CL_fueledFns mode eager env).defeq d a b) r
Proof
  rw [CL_Cached_Runs_def, CL_defeqBody_atF] >>
  qexists_tac `FF + 1` >>
  simp [CL_fueledFns_def, CL_isDefEqCore_succ]
QED

(* Lean: ConLeche.Cached.CSOK.defeq_insert  Verify_Cached_KnotC.lean:271 *)
Theorem CL_Cached_CSOK_defeq_insert:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(s:CL_Cached_CState) (d:num) (a:CL_Expr) (b:CL_Expr) (r:bool).
       CL_Cached_CSOK mode eager env s ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Cached_Runs (CL_defeqBody_FueledM mode eager (CL_fueledFns mode eager env) env d a b) r ==>
       CL_Cached_CSOK mode eager env
         (<| constTyAt := s.constTyAt ; constValAt := s.constValAt ; ruleBodyAt := s.ruleBodyAt ; whnfCoreC := s.whnfCoreC ; whnfCoreCheapC := s.whnfCoreCheapC ; whnfC := s.whnfC ; inferC := s.inferC ; inferIOC := s.inferIOC ; defeqC := (s.defeqC |+ ((a, b), r)) ; lsimpC := s.lsimpC ; lnzC := s.lnzC ; eqvC := s.eqvC ; instC := s.instC ; eagerMemos := s.eagerMemos ; maxNatSize := s.maxNatSize |> : CL_Cached_CState))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Cached_Runs _ _` mp_tac >>
  rw [CL_Cached_Runs_def, CL_defeqBody_atF] >>
  `CL_isDefEqCore mode eager env (FF + 1) d a b = CL_Except_ok r`
    by simp [CL_isDefEqCore_succ] >>
  imp_res_tac CL_Expr_WScoped_to_wscopedB >>
  `?fuel. !d'. CL_Expr_wscopedB d' a ==> CL_Expr_wscopedB d' b ==>
                 CL_isDefEqCore mode eager env fuel d' a b = CL_Except_ok r`
    by (qexists_tac `FF + 1` >> rpt strip_tac >>
        qpat_x_assum `CL_EnvWF env`
          (mp_tac o MATCH_MP (SPECL [``mode:CL_CheckMode``, ``eager:bool``, ``env:CL_Env``]
               CL_isDefEqCore_depth_inv)) >>
        disch_then (qspecl_then [`FF + 1`, `d'`, `d`, `a`, `b`] mp_tac) >> simp []) >>
  qpat_x_assum `CL_Cached_CSOK _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Cached_CSOK_def]) >>
  simp [CL_Cached_CSOK_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  rpt gen_tac >> simp [FLOOKUP_UPDATE] >>
  IF_CASES_TAC
  >- (gvs [] >> strip_tac >> gvs [] >> qexists_tac `fuel` >> simp []) >>
  gvs [] >> strip_tac >>
  qpat_x_assum `!x y z. FLOOKUP s.defeqC (x,y) = SOME z ==> _`
    (drule_then ACCEPT_TAC)
QED
