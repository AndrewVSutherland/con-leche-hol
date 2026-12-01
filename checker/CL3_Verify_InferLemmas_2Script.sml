Theory CL3_Verify_InferLemmas_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_Env CLT_Kernel_Env
  CLT_Kernel_CoreDefs CLT3_Kernel_Core CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Knot_1
  CL3_Verify_Knot_2 CL3_Verify_Mono_1 CL3_Verify_Mono_3 CL3_Verify_InferLemmas_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.inferTypeCore_forall_inv  Verify_InferLemmas.lean:230 *)
Theorem CL_inferTypeCore_forall_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (ty:CL_Expr) (body:CL_Expr) (t:CL_Expr).
    CL_inferTypeCore mode eager env (fuel + 1) d (CL_Expr_forallE ty body) = CL_Except_ok t ==>
    (?(tty:CL_Expr) (u:CL_Level) (bt:CL_Expr) (v:CL_Level).
       CL_inferTypeCore mode eager env fuel d ty = CL_Except_ok tty /\
       CL_whnf mode eager env fuel d tty = CL_Except_ok (CL_Expr_sort u) /\
       CL_inferTypeCore mode eager env fuel (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) =
         CL_Except_ok bt /\
       CL_ensureSortCore mode eager env fuel (d + 1) bt = CL_Except_ok v /\
       t = CL_Expr_sort (CL_Level_imax u v))
Proof
  rpt gen_tac >>
  simp [CL_inferTypeCore_succ, CL_inferBody_CheckM_def, CL_infer_def,
        CL3_Verify_Knot_2Theory.CL_whnf_def, CL_ensureSort_def, CL_Except_bind_ok] >>
  disch_then (qx_choose_then `tty` (CONJUNCTS_THEN2 ASSUME_TAC
    (qx_choose_then `w` strip_assume_tac))) >>
  Cases_on `w` >> gvs [CL_Except_bind_ok] >> metis_tac []
QED

(* Lean: ConLeche.ensureSortCore_inv  Verify_InferLemmas.lean:276 *)
Theorem CL_ensureSortCore_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (t:CL_Expr) (u:CL_Level).
    CL_ensureSortCore mode eager env fuel d t = CL_Except_ok u ==>
    CL_whnf mode eager env fuel d t = CL_Except_ok (CL_Expr_sort u)
Proof
  rpt gen_tac >>
  simp [CL_ensureSortCore_def, CL_ensureSort_CheckM_def,
        CL3_Verify_Knot_2Theory.CL_whnf_def, CL_Except_bind_ok] >>
  disch_then (qx_choose_then `w` strip_assume_tac) >>
  Cases_on `w` >> gvs []
QED

(* Lean: ConLeche.inferTypeCore_letE_inv  Verify_InferLemmas.lean:308 *)
Theorem CL_inferTypeCore_letE_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (ty:CL_Expr) (v:CL_Expr) (b:CL_Expr) (t:CL_Expr).
    CL_inferTypeCore mode eager env (fuel + 1) d (CL_Expr_letE ty v b) = CL_Except_ok t ==>
    (?(tty:CL_Expr) (u:CL_Level) (tv:CL_Expr).
       CL_inferTypeCore mode eager env fuel d ty = CL_Except_ok tty /\
       CL_ensureSortCore mode eager env fuel d tty = CL_Except_ok u /\
       CL_inferTypeCore mode eager env fuel d v = CL_Except_ok tv /\
       CL_isDefEqCore mode eager env fuel d tv ty = CL_Except_ok T /\
       CL_inferTypeCore mode eager env fuel d (CL_Expr_instantiate1 b v 0) = CL_Except_ok t)
Proof
  simp [CL_inferTypeCore_succ, CL_inferBody_CheckM_def, CL_infer_def,
        CL_ensureSort_def, GSYM CL_isDefEqCore_def, CL_Except_bind_ok,
        CL_Except_bind_simps] >>
  rpt strip_tac >> gvs [AllCaseEqs()] >> metis_tac []
QED

(* Lean: ConLeche.whnfCore_letE_inv  Verify_InferLemmas.lean:341 *)
Theorem CL_whnfCore_letE_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (ty:CL_Expr) (v:CL_Expr) (b:CL_Expr) (e':CL_Expr) (c:bool).
    CL_whnfCore mode eager env (fuel + 1) d (CL_Expr_letE ty v b) c = CL_Except_ok e' ==>
    CL_whnfCore mode eager env fuel d (CL_Expr_instantiate1 b v 0) c = CL_Except_ok e'
Proof
  simp [CL_whnfCore_succ, CL_whnfCoreBody_CheckM_def,
        CL3_Verify_Knot_2Theory.CL_whnfCore_def]
QED

(* Lean: ConLeche.whnf_forallE_eq  Verify_InferLemmas.lean:358 *)
Theorem CL_whnf_forallE_eq:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (t:CL_Expr) (b:CL_Expr) (e':CL_Expr).
    CL_whnf mode eager env fuel d (CL_Expr_forallE t b) = CL_Except_ok e' ==> e' = CL_Expr_forallE t b
Proof
  rpt strip_tac >>
  `fuel <= (fuel + 1) + 1` by simp [GSYM ADD_ASSOC, LESS_EQ_ADD] >>
  `CL_whnf mode eager env ((fuel + 1) + 1) d (CL_Expr_forallE t b) = CL_Except_ok e'`
    by metis_tac [CL_whnf_mono] >>
  strip_assume_tac CL_whnfLoopFuel_succ >>
  qpat_x_assum `CL_whnf _ _ _ ((_ + 1) + 1) _ _ = _` mp_tac >>
  simp [CL_whnf_succ, CL_whnfBody_CheckM_def] >>
  fs [Once (REWRITE_RULE [ADD1] CL_whnfLoop_CheckM_def), CL_whnfStep_CheckM_def,
      CL3_Verify_Knot_2Theory.CL_whnfCore_def, CL_whnfCore_succ,
      CL_whnfCoreBody_CheckM_def, CL_reduceNat_CheckM_def, CL_Except_bind_simps,
      CL_unfoldDefinition_def, CL_Expr_getAppFn_def]
QED

(* Lean: ConLeche.inferTypeCore_app_inv'  Verify_InferLemmas.lean:375 *)
Theorem CL_inferTypeCore_app_inv':
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (f:CL_Expr) (a:CL_Expr) (t:CL_Expr).
    CL_inferTypeCore mode eager env fuel d (CL_Expr_app f a) = CL_Except_ok t ==>
    (?(tf:CL_Expr) (ty':CL_Expr) (body':CL_Expr).
       CL_inferTypeCore mode eager env fuel d f = CL_Except_ok tf /\
       CL_whnf mode eager env fuel d tf = CL_Except_ok (CL_Expr_forallE ty' body') /\
       t = CL_Expr_instantiate1 body' a 0 /\
       (?(ta:CL_Expr).
          CL_inferTypeCore mode eager env fuel d a = CL_Except_ok ta /\
          CL_isDefEqCore mode (CL_argEager eager a) env fuel d ta ty' = CL_Except_ok T))
Proof
  rpt gen_tac >> Cases_on `fuel` >> simp [CL_inferTypeCore_zero] >>
  rewrite_tac [ADD1] >> strip_tac >>
  drule CL_inferTypeCore_app_inv >> strip_tac >>
  qexistsl_tac [`tf`, `ty'`, `body'`] >> simp [] >>
  conj_tac >- (irule CL_inferTypeCore_mono >> qexists_tac `n` >> simp [LESS_EQ_ADD]) >>
  conj_tac >- (irule CL_whnf_mono >> qexists_tac `n` >> simp [LESS_EQ_ADD]) >>
  qexists_tac `ta` >>
  conj_tac >- (irule CL_inferTypeCore_mono >> qexists_tac `n` >> simp [LESS_EQ_ADD]) >>
  irule CL_isDefEqCore_mono >> qexists_tac `n` >> simp [LESS_EQ_ADD]
QED

(* Lean: ConLeche.Expr.getAppFn_mkAppN  Verify_InferLemmas.lean:460 *)
Theorem CL_Expr_getAppFn_mkAppN:
  !(args:CL_Expr list) (f:CL_Expr). CL_Expr_getAppFn (CL_Expr_mkAppN f args) = CL_Expr_getAppFn f
Proof
  Induct >> simp [CL_Expr_mkAppN_def, CL_Expr_getAppFn_def]
QED

(* Lean: ConLeche.Expr.getAppArgs_mkAppN  Verify_InferLemmas.lean:469 *)
Theorem CL_Expr_getAppArgs_mkAppN:
  !(args:CL_Expr list) (f:CL_Expr).
    CL_Expr_getAppArgs (CL_Expr_mkAppN f args) = CL_Expr_getAppArgs f ++ args
Proof
  Induct >> simp [CL_Expr_mkAppN_def, CL_Expr_getAppArgs_def, APPEND_ASSOC]
QED

(* Lean: ConLeche.reduceProjCore_inv  Verify_InferLemmas.lean:478 *)
Theorem CL_reduceProjCore_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (sn:CL_Name) (i:num) (c:CL_Expr) (m:CL_Expr).
    CL_reduceProjCoreFueled mode eager env fuel d sn i c = CL_Except_ok (SOME m) ==>
    (?(e3:CL_Expr) (us:CL_Level list) (entry:CL_ProjEntry).
       CL_projLitToCtorFueled mode eager env fuel d c = CL_Except_ok e3 /\
       CL_Expr_getAppFn e3 = CL_Expr_const entry.ctor us /\
       CL_Env_findProjQ env sn i = SOME entry /\
       i < entry.numFields /\
       LENGTH (CL_Expr_getAppArgs e3) = entry.numParams + entry.numFields /\
       LENGTH us = LENGTH entry.levelParams /\
       m = CL_List_getD (CL_Expr_getAppArgs e3) (entry.numParams + i) (CL_Expr_bvar 0) /\
       CL_projCertAt env (CL_CheckMode_verifiedChecks mode) entry.ctor (CL_Expr_getAppArgs e3))
Proof
  rpt gen_tac >>
  simp [CL_reduceProjCoreFueled_def, CL_reduceProjCore_CheckM_def,
        GSYM CL_projLitToCtorFueled_def, CL_Except_bind_ok] >>
  disch_then (qx_choose_then `e3` strip_assume_tac) >>
  Cases_on `CL_Env_findProjQ env sn i` >> gvs [] >>
  Cases_on `CL_Expr_getAppFn e3` >> gvs [] >>
  qpat_x_assum `(if _ then _ else _) = _` mp_tac >>
  rpt IF_CASES_TAC >> gvs [] >> metis_tac []
QED
