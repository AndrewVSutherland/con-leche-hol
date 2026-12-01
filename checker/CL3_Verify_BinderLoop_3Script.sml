Theory CL3_Verify_BinderLoop_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Prelude CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_Env CLT_Kernel_Name CLT_Kernel_ExprOps
  CL_Kernel_ExprOps_1 CL3_Kernel_TypeChecker_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Mono_1 CL3_Verify_Mono_3 CL3_Verify_BinderLoop_1 CL3_Verify_BinderLoop_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.inferPisWrap_sort  Verify_BinderLoop.lean:509 *)
Theorem CL_inferPisWrap_sort:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (stk:CL_Level list) (j:num) (v:CL_Level) (FF:num).
    2 <= FF ==>
    CL_inferPisWrap_CheckM (CL_pureFns mode eager env FF) env d stk j (CL_Expr_sort v) =
      CL_Except_map CL_Expr_sort (CL_inferPisOut_CheckM stk v)
Proof
  ntac 4 gen_tac >> Induct >>
  simp [CL_inferPisWrap_CheckM_def, CL_inferPisOut_CheckM_def, CL_Except_map_def] >>
  rpt strip_tac >>
  ‘CL_whnf mode eager env FF (d + (j + 1)) (CL_Expr_sort v) =
    CL_Except_ok (CL_Expr_sort v)’ by
    (‘FF = (FF - 2) + 2’ by decide_tac >>
     metis_tac [CL_whnf_sort]) >>
  simp [GSYM CL_ensureSortCore_def, CL_ensureSortCore_eq, CL_Except_bind_simps]
QED

Theorem binderLoop_map_bind:
  CL_Except_bind m (\x. CL_Except_ok (f x)) = CL_Except_map f m
Proof
  Cases_on ‘m’ >> simp [CL_Except_bind_simps, CL_Except_map_def]
QED

(* Lean: ConLeche.inferPisLeaf_sound  Verify_BinderLoop.lean:533 *)
Theorem CL_inferPisLeaf_sound:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (t:CL_Expr) (k:num) (fvs:CL_Expr list) (stk:CL_Level list) (FF:num) (res:CL_Expr).
    LENGTH stk = k ==>
    1 <= k ==>
    CL_inferPisLeaf_CheckM (CL_pureFns mode eager env FF) d t k fvs stk = CL_Except_ok res ==>
    (?(F':num).
       CL_Except_bind (CL_inferTypeCore mode eager env F' (d + k) (CL_Expr_instantiateList t fvs 0)) (\(bt:CL_Expr).
       CL_inferPisWrap_CheckM (CL_pureFns mode eager env F') env d stk (k - 1) bt) =
         CL_Except_ok res)
Proof
  rpt strip_tac >>
  qpat_x_assum ‘CL_inferPisLeaf_CheckM _ _ _ _ _ _ = _’
    (strip_assume_tac o SIMP_RULE (srw_ss())
      [CL_inferPisLeaf_CheckM_def, GSYM CL_inferTypeCore_def,
       GSYM CL3_Kernel_TypeChecker_1Theory.CL_whnf_def, CL_Except_bind_ok]) >>
  RULE_ASSUM_TAC (REWRITE_RULE [GSYM CL3_Kernel_TypeChecker_1Theory.CL_whnf_def]) >>
  rename1 ‘CL_whnf mode eager env FF (d + k) a = CL_Except_ok w’ >>
  Cases_on ‘w’ >> fs [binderLoop_map_bind] >>
  rename1 ‘CL_whnf mode eager env FF (d + k) a = CL_Except_ok (CL_Expr_sort l)’ >>
  Cases_on ‘stk’ >- (fs [] >> decide_tac) >>
  qexists_tac ‘MAX FF 2’ >>
  ‘FF <= MAX FF 2 /\ 2 <= MAX FF 2’ by simp [MAX_DEF] >>
  ‘CL_inferTypeCore mode eager env (MAX FF 2) (d + k)
     (CL_Expr_instantiateList t fvs 0) = CL_Except_ok a’ by
    metis_tac [CL_inferTypeCore_mono] >>
  ‘CL_whnf mode eager env (MAX FF 2) (d + k) a = CL_Except_ok (CL_Expr_sort l)’ by
    metis_tac [CL_whnf_mono] >>
  ‘k - 1 + 1 = k’ by decide_tac >>
  fs [CL_Except_bind_simps, CL_inferPisWrap_CheckM_def, GSYM CL_ensureSortCore_def,
      CL_ensureSortCore_eq, CL_inferPisWrap_sort, CL_inferPisOut_CheckM_def]
QED

(* Lean: ConLeche.inferPis_sound  Verify_BinderLoop.lean:583 *)
Theorem CL_inferPis_sound:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (fuel:num) (t:CL_Expr) (k:num) (fvs:CL_Expr list) (stk:CL_Level list) (FF:num) (res:CL_Expr).
    LENGTH stk = k ==>
    1 <= k ==>
    CL_inferPis_CheckM (CL_pureFns mode eager env FF) d fuel t k fvs stk = CL_Except_ok res ==>
    (?(F':num).
       CL_Except_bind (CL_inferTypeCore mode eager env F' (d + k) (CL_Expr_instantiateList t fvs 0)) (\(bt:CL_Expr).
       CL_inferPisWrap_CheckM (CL_pureFns mode eager env F') env d stk (k - 1) bt) =
         CL_Except_ok res)
Proof
  ntac 4 gen_tac >> Induct
  >- (rpt strip_tac >> fs [CL_inferPis_zero_CheckM] >>
      metis_tac [CL_inferPisLeaf_sound]) >>
  rpt strip_tac >>
  Cases_on ‘?ty body. t = CL_Expr_forallE ty body’
  >- (
    qpat_x_assum ‘?ty body. _’ strip_assume_tac >>
    qpat_x_assum ‘t = CL_Expr_forallE _ _’ SUBST_ALL_TAC >>
    qpat_x_assum ‘CL_inferPis_CheckM _ _ _ _ _ _ _ = _’
      (strip_assume_tac o SIMP_RULE (srw_ss())
        [ADD1, CL_inferPis_succ_pi_CheckM, GSYM CL_inferTypeCore_def,
         GSYM CL3_Kernel_TypeChecker_1Theory.CL_whnf_def, CL_Except_bind_ok]) >>
    RULE_ASSUM_TAC (REWRITE_RULE [GSYM CL3_Kernel_TypeChecker_1Theory.CL_whnf_def]) >>
    rename1 ‘CL_whnf mode eager env FF (d + k) tty = CL_Except_ok w’ >>
    Cases_on ‘w’ >> fs [] >>
    rename1 ‘CL_whnf mode eager env FF (d + k) tty = CL_Except_ok (CL_Expr_sort u)’ >>
    qpat_x_assum ‘CL_inferPis_CheckM _ _ _ body _ _ _ = _’
      (fn th =>
        first_x_assum (qspecl_then
          [‘body’, ‘CL_Expr_fvar (d + k) (CL_Expr_instantiateList ty fvs 0) :: fvs’,
           ‘u :: stk’, ‘FF’, ‘res’] mp_tac) >>
        simp [th, ADD1]) >>
    disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [CL_Except_bind_ok]) >>
    rename1 ‘CL_inferTypeCore mode eager env FF' (d + (k + 1)) _ = CL_Except_ok bt’ >>
    qpat_x_assum ‘CL_inferPisWrap_CheckM _ _ _ (u :: stk) _ _ = _’
      (strip_assume_tac o SIMP_RULE (srw_ss())
        [CL_inferPisWrap_CheckM_def, GSYM CL_ensureSortCore_def, CL_Except_bind_ok]) >>
    RULE_ASSUM_TAC (ONCE_REWRITE_RULE [GSYM ADD_ASSOC]) >>
    rename1 ‘CL_ensureSortCore mode eager env FF' (d + (k + 1)) bt = CL_Except_ok v’ >>
    qexists_tac ‘MAX FF FF' + 1’ >>
    ‘FF <= MAX FF FF' /\ FF' <= MAX FF FF'’ by simp [MAX_DEF] >>
    ‘CL_inferTypeCore mode eager env (MAX FF FF') (d + k)
       (CL_Expr_instantiateList ty fvs 0) = CL_Except_ok tty’ by
      metis_tac [CL_inferTypeCore_mono] >>
    ‘CL_whnf mode eager env (MAX FF FF') (d + k) tty = CL_Except_ok (CL_Expr_sort u)’ by
      metis_tac [CL_whnf_mono] >>
    ‘CL_inferTypeCore mode eager env (MAX FF FF') (d + (k + 1))
       (CL_Expr_instantiateList body
         (CL_Expr_fvar (d + k) (CL_Expr_instantiateList ty fvs 0) :: fvs) 0) = CL_Except_ok bt’ by
      metis_tac [CL_inferTypeCore_mono] >>
    ‘CL_ensureSortCore mode eager env (MAX FF FF') (d + (k + 1)) bt = CL_Except_ok v’ by
      metis_tac [CL_ensureSortCore_mono] >>
    ‘FF' <= MAX FF FF' + 1’ by decide_tac >>
    fs [CL_Expr_instantiateList_def, CL_inferTypeCore_forallE_eq, CL_Except_bind_simps,
        GSYM (SIMP_RULE (srw_ss()) []
          (Q.SPECL [‘vs’, ‘e’, ‘v0’, ‘0’] CL_Expr_instantiateList_cons))] >>
    metis_tac [CL_inferPisWrap_mono]) >>
  ‘!ty body. t <> CL_Expr_forallE ty body’ by metis_tac [] >>
  fs [ADD1, CL_inferPis_succ_ne_pi_CheckM] >>
  metis_tac [CL_inferPisLeaf_sound]
QED
