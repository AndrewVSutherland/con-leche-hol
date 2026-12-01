Theory CL3_Verify_Deep_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CL_Verify_Shift_1 CLT3_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_Name
  CLT_Kernel_Name CLT_Verify_Inductives_NestedRead CLT_Kernel_ExprOps CLT3_Kernel_Core CLT_Kernel_CoreDefs
  CLT3_Kernel_Env CLT_Kernel_Basis_Names CL_Verify_InstLevels_1 CLT_Kernel_Level CL_Verify_EnvWF_1
  CLT_Verify_EnvWF CLT_Verify_Shift CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2
  CL3_Verify_InferLeaves_3 CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6
  CL3_Verify_InferLeaves_7 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3
  CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7
  CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11
  CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15
  CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19
  CL3_Verify_InferLemmas_20 CL3_Verify_Shift_1 CL3_Verify_Shift_2 CL3_Verify_Deep_1 CL3_Verify_Deep_2
  CL3_Verify_Deep_3 CL3_Verify_Deep_4 CL3_Verify_Deep_5 CL3_Verify_Deep_6 CL3_Verify_Deep_7 CL3_Verify_Deep_8
  CL3_Verify_Deep_9 CL3_Verify_Deep_10 CL3_Verify_Deep_11 CL3_Verify_Deep_12
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem infer_step_shift_bind[local]:
  !sh : CL_Expr -> CL_Expr.
    !x x' g g'.
      x' = CL_Except_map sh x /\
      (!a. x = CL_Except_ok a ==> g' (sh a) = CL_Except_map sh (g a)) ==>
      CL_Except_bind x' g' = CL_Except_map sh (CL_Except_bind x g)
Proof
  rpt gen_tac >> strip_tac >> Cases_on `x` >>
  gvs [CL_Except_map_def,CL_Except_bind_simps] >>
  first_x_assum (mp_tac o Q.SPEC `a`) >>
  Cases_on `g a` >> simp [CL_Except_map_def]
QED

Theorem infer_step_map_simps[local]:
  (CL_Except_map f (CL_Except_error e) = CL_Except_error e) /\
  (CL_Except_map f (CL_Except_ok a) = CL_Except_ok (f a))
Proof
  simp [CL_Except_map_def]
QED

val monad_simps = [infer_step_map_simps, CL_Except_bind_simps];
val shift_clauses = CONJUNCTS CL_Expr_shiftFrom_def;
val shifts = CL_shiftFrom_fvar :: hd shift_clauses :: List.drop (shift_clauses, 2);
val shift_bind = ho_match_mp_tac (Q.SPEC `CL_Expr_shiftFrom p` infer_step_shift_bind);
val eq_bind = irule CL_bind_rel_eq >> reverse conj_tac;
val infer_scope = metis_tac [CL_inferTypeCore_WScoped];
val scoped_ih = first_assum irule >> simp [] >> infer_scope;
val shift_infer = shift_bind >> conj_tac
  >- (simp [] >> first_assum irule >> simp []) >> rpt strip_tac;
val shift_whnf = shift_bind >> conj_tac >- scoped_ih >> rpt strip_tac >>
  rename1 `CL_whnf _ _ _ _ _ _ = CL_Except_ok w`;
val binder_start = shift_infer >> shift_whnf >> Cases_on `w` >> simp (shifts @ monad_simps);

val scope_open =
  rename1 `CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0` >>
  `CL_Expr_WScoped (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)` by
    (irule CL_Expr_WScoped_instantiate1 >> simp []);

val body_at_shifted_depth = fn pat => fn exp =>
  `d + 1 + 1 = d + 2` by decide_tac >>
  qpat_assum pat (qspecl_then [`p`,`d + 1`] mp_tac) >>
  impl_tac >- decide_tac >> disch_then (qspec_then exp mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `d + 1 + 1 = d + 2` (fn ar => disch_then (ACCEPT_TAC o REWRITE_RULE [ar]));

val open_body_shift = simp [GSYM CL_Expr_shiftFrom_instantiate1] >> scope_open >>
  body_at_shifted_depth `!p d. p <= d ==> !e. _ ==> CL_inferTypeCore _ _ _ _ _ _ = _`
    `CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0`;

(* Lean: ConLeche.infer_step  Verify_Deep.lean:1797 *)
Theorem CL_infer_step:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num).
    CL_EnvWF env ==> CL_ShiftClaims mode eager env fuel ==> CL_InferShift mode eager env (fuel + 1)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  qspecl_then [`mode`,`eager`,`env`,`fuel`] mp_tac CL_ensureSort_shift >>
  impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  fs [CL_ShiftClaims_def, CL_InferShift_def, CL_WhnfShift_def, CL_DefEqShift_def] >>
  rw [CL_InferShift_def] >> Cases_on `e` >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [CL_Expr_WScoped_def]) >>
  rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  SIMP_TAC (srw_ss()) ([CL_inferTypeCore_succ, CL_inferBody_CheckM_def,
    GSYM CL_inferTypeCore_def, CL3_Verify_Knot_2Theory.CL_whnf_def,
    GSYM CL_isDefEqCore_def] @ shifts @ monad_simps) >-
  (* fvar *)
  (rename1 `idx < d` >> Cases_on `p <= idx` >>
   simp ([CL_shiftTy_def,CL_shiftIdx_def] @ monad_simps) >>
   `idx < d + 1` by decide_tac >> simp [] >> ONCE_REWRITE_TAC [EQ_SYM_EQ] >>
   irule CL_Expr_shiftFrom_eq_self >> irule CL_Expr_fvarsBelow_mono >>
   qexists_tac `idx` >> simp [CL_Expr_WScoped_fvarsBelow] >> decide_tac) >-
  (* const *)
  (BasicProvers.TOP_CASE_TAC >> simp monad_simps >> IF_CASES_TAC >> simp monad_simps >>
   ONCE_REWRITE_TAC [EQ_SYM_EQ] >> irule CL_Expr_shiftFrom_eq_self_of_not_hasFvar >>
   simp [CL_Expr_hasFvar_instantiateLevelParams] >>
   metis_tac [CL_EnvWF_def, CL_ConstWF_def, CL_Env_findQ_mem]) >-
  (* app *)
  (binder_start >>
   rename1 `CL_whnf _ _ _ _ _ tf = CL_Except_ok (CL_Expr_forallE ty body)` >>
   `CL_Expr_WScoped d tf` by infer_scope >>
   `CL_Expr_WScoped d (CL_Expr_forallE ty body)` by metis_tac [CL_whnf_WScoped] >>
   fs [CL_Expr_WScoped_def] >> rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
   shift_infer >> eq_bind >-
   (simp [CL_defeqArg_def, CL_argEager_def, CL_isEagerReduce_shiftFrom] >>
    rename1 `CL_Expr_isEagerReduce arg` >> Cases_on `CL_Expr_isEagerReduce arg` >>
    simp [] >> scoped_ih) >>
   rpt strip_tac >> simp (CL_Expr_shiftFrom_instantiate1_gen :: monad_simps) >>
   IF_CASES_TAC >> simp (CL_Expr_shiftFrom_instantiate1_gen :: monad_simps)) >-
  (* lambda *)
  (binder_start >> shift_bind >> conj_tac >- open_body_shift >>
   rpt strip_tac >> simp (GSYM CL_Expr_shiftFrom_abstract1 :: shifts @ monad_simps)) >-
  (* forall *)
  (binder_start >> shift_bind >> conj_tac >- open_body_shift >> rpt strip_tac >> eq_bind >-
   (scope_open >> rename1 `CL_inferTypeCore _ _ _ _ (d + 1) _ = CL_Except_ok bt` >>
    `CL_Expr_WScoped (d + 1) bt` by infer_scope >>
    body_at_shifted_depth `!p d. p <= d ==> !e. _ ==> CL_ensureSort_CheckM _ _ _ _ = _` `bt`) >>
   simp (shifts @ monad_simps)) >-
  (* let *)
  (shift_infer >> eq_bind >- scoped_ih >> rpt strip_tac >> BETA_TAC >>
   shift_infer >> eq_bind >- scoped_ih >> rpt strip_tac >> simp monad_simps >>
   IF_CASES_TAC >> simp (GSYM CL_Expr_shiftFrom_instantiate1_gen :: monad_simps) >>
   first_assum irule >> simp [] >> irule CL_Expr_WScoped_instantiate1_gen >> simp []) >-
  (* literal *)
  (rename1 `CL_Expr_lit l` >> Cases_on `l` >> simp [CL_inferBody_CheckM_def] >>
   IF_CASES_TAC >> simp (shifts @ monad_simps)) >-
  (* projection *)
  (shift_infer >> shift_whnf >> simp [CL_Expr_getAppFn_shiftFrom] >>
   Cases_on `CL_Expr_getAppFn w` >> simp (shifts @ monad_simps) >>
   BasicProvers.TOP_CASE_TAC >> simp (CL_Expr_getAppArgs_shiftFrom :: monad_simps) >>
   IF_CASES_TAC >> simp monad_simps >>
   rename1 `CL_Except_ok (CL_ProjEntry_typeAt entry us (CL_Expr_getAppArgs w) pe)` >>
   `CL_Expr_shiftFrom p (CL_ProjEntry_typeAt entry us (CL_Expr_getAppArgs w) pe) =
    CL_ProjEntry_typeAt entry us (MAP (CL_Expr_shiftFrom p) (CL_Expr_getAppArgs w))
      (CL_Expr_shiftFrom p pe)` by
     (rpt (qpat_x_assum `!x. _` (K ALL_TAC)) >> metis_tac [CL_ProjEntry_typeAt_shiftFrom]) >>
   irule CL_bind_rel_eq >> simp monad_simps)
QED
