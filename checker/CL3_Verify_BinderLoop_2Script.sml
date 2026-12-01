Theory CL3_Verify_BinderLoop_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_ExprOps CLT_Kernel_Env
  CL_Kernel_ExprOps_1 CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_AbstractRange_1
  CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_Mono_1
  CL3_Verify_Mono_2 CL3_Verify_Mono_3 CL3_Verify_BinderLoop_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.inferLams_atF  Verify_BinderLoop.lean:278 *)
Theorem CL_inferLams_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (fuel:num) (t:CL_Expr) (k:num) (fvs:CL_Expr list) (stk:CL_Expr list) (FF:num).
    CL_inferLams_FueledM (CL_fueledFns mode eager env) d fuel t k fvs stk FF =
      CL_inferLams_CheckM (CL_pureFns mode eager env FF) d fuel t k fvs stk
Proof
  rpt gen_tac >> qid_spec_tac `stk` >> qid_spec_tac `fvs` >>
  qid_spec_tac `k` >> qid_spec_tac `t` >> qid_spec_tac `fuel` >>
  Induct >> simp [CL_inferLams_FueledM_def, CL_inferLams_CheckM_def,
                  CL_inferLamsLeaf_atF] >>
  Cases >> simp [CL_inferLams_FueledM_def, CL_inferLams_CheckM_def,
                 CL_inferLamsLeaf_atF] >>
  simp [CL_FueledM_bind_def, CL_fueledFns_def,
                 CL_infer_def, CL3_Verify_Knot_2Theory.CL_whnf_def] >>
  rpt gen_tac >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> gen_tac >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> Cases >>
  simp [CL_FueledM_throw_def, GSYM CL_fueledFns_def]
QED

(* Lean: ConLeche.inferPisOut_atF  Verify_BinderLoop.lean:302 *)
Theorem CL_inferPisOut_atF:
  !(stk:CL_Level list) (v:CL_Level) (FF:num). CL_inferPisOut_FueledM stk v FF = CL_inferPisOut_CheckM stk v
Proof
  Induct >> simp [CL_inferPisOut_FueledM_def, CL_inferPisOut_CheckM_def,
                  CL_FueledM_pure_def]
QED

(* Lean: ConLeche.inferPisLeaf_atF  Verify_BinderLoop.lean:309 *)
Theorem CL_inferPisLeaf_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (t:CL_Expr) (k:num) (fvs:CL_Expr list) (stk:CL_Level list) (FF:num).
    CL_inferPisLeaf_FueledM (CL_fueledFns mode eager env) d t k fvs stk FF =
      CL_inferPisLeaf_CheckM (CL_pureFns mode eager env FF) d t k fvs stk
Proof
  simp [CL_inferPisLeaf_FueledM_def, CL_inferPisLeaf_CheckM_def,
        CL_FueledM_bind_def, CL_fueledFns_def, CL_infer_def,
        CL3_Verify_Knot_2Theory.CL_whnf_def] >> rpt gen_tac >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> gen_tac >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> Cases >>
  simp [CL_inferPisOut_atF, CL_FueledM_bind_def, CL_FueledM_pure_def,
        CL_FueledM_throw_def]
QED

(* Lean: ConLeche.inferPis_atF  Verify_BinderLoop.lean:327 *)
Theorem CL_inferPis_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (fuel:num) (t:CL_Expr) (k:num) (fvs:CL_Expr list) (stk:CL_Level list) (FF:num).
    CL_inferPis_FueledM (CL_fueledFns mode eager env) d fuel t k fvs stk FF =
      CL_inferPis_CheckM (CL_pureFns mode eager env FF) d fuel t k fvs stk
Proof
  rpt gen_tac >> qid_spec_tac `stk` >> qid_spec_tac `fvs` >>
  qid_spec_tac `k` >> qid_spec_tac `t` >> qid_spec_tac `fuel` >>
  Induct >> simp [CL_inferPis_FueledM_def, CL_inferPis_CheckM_def,
                  CL_inferPisLeaf_atF] >>
  Cases >> simp [CL_inferPis_FueledM_def, CL_inferPis_CheckM_def,
                 CL_inferPisLeaf_atF] >>
  simp [CL_FueledM_bind_def, CL_fueledFns_def,
                 CL_infer_def, CL3_Verify_Knot_2Theory.CL_whnf_def] >>
  rpt gen_tac >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> gen_tac >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> Cases >>
  simp [CL_FueledM_throw_def, GSYM CL_fueledFns_def]
QED

(* Lean: ConLeche.inferLamsOut_wrap  Verify_BinderLoop.lean:359 *)
Theorem CL_inferLamsOut_wrap:
  !(d:num) (stk:CL_Expr list) (j:num) (bt:CL_Expr).
    LENGTH stk = j + 1 ==>
    CL_inferLamsOut_CheckM d stk j (CL_Expr_abstractRange bt d (j + 1) 0) =
      CL_inferLamsWrap_CheckM d stk j bt
Proof
  gen_tac >> Induct >> simp [] >> rpt gen_tac >> strip_tac >>
  simp [CL_inferLamsOut_CheckM_def, CL_inferLamsWrap_CheckM_def] >>
  rename1 `CL_inferLamsWrap_CheckM d rest (j - 1) (CL_Expr_forallE ty _)` >>
  Cases_on `rest` >-
   (`j = 0` by fs [] >>
    gvs [CL_inferLamsOut_CheckM_def, CL_inferLamsWrap_CheckM_def,
         CL_abstractRange_succ, CL_abstractRange_zero, GSYM ADD1]) >>
  `(j - 1) + 1 = j` by (fs [] >> decide_tac) >>
  `CL_Expr_abstractRange (CL_Expr_forallE ty (CL_Expr_abstract1 bt (d + j) 0))
      d ((j - 1) + 1) 0 =
   CL_Expr_forallE (CL_Expr_abstractRange ty d j 0)
                    (CL_Expr_abstractRange bt d (j + 1) 0)` by
   (asm_rewrite_tac [] >>
    PURE_ONCE_REWRITE_TAC [CL_abstractRange_succ] >>
    simp [CL_Expr_abstractRange_def]) >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  first_x_assum irule >> fs [] >> decide_tac
QED

(* Lean: ConLeche.inferLamsLeaf_sound  Verify_BinderLoop.lean:401 *)
Theorem CL_inferLamsLeaf_sound:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (t:CL_Expr) (k:num) (fvs:CL_Expr list) (stk:CL_Expr list) (FF:num) (res:CL_Expr).
    LENGTH stk = k ==>
    CL_inferLamsLeaf_CheckM (CL_pureFns mode eager env FF) d t k fvs stk = CL_Except_ok res ==>
    (?(F':num).
       CL_Except_bind (CL_inferTypeCore mode eager env F' (d + k) (CL_Expr_instantiateList t fvs 0)) (\(bt:CL_Expr).
       CL_inferLamsWrap_CheckM d stk (k - 1) bt) =
         CL_Except_ok res)
Proof
  rpt gen_tac >> strip_tac >> disch_tac >>
  qpat_x_assum `CL_inferLamsLeaf_CheckM _ _ _ _ _ _ = _`
    (strip_assume_tac o SIMP_RULE (srw_ss ())
      [CL_inferLamsLeaf_CheckM_def, CL_infer_def, CL_Except_bind_ok]) >>
  qexists_tac `FF` >> asm_simp_tac (srw_ss ()) [CL_okB_bind] >> Cases_on `stk` >-
    gvs [CL_inferLamsOut_CheckM_def, CL_inferLamsWrap_CheckM_def,
         CL_abstractRange_zero] >>
  `(k - 1) + 1 = k` by (fs [] >> decide_tac) >>
  `CL_inferLamsOut_CheckM d (h::t') (k - 1) (CL_Expr_abstractRange bt d k 0) =
   CL_inferLamsWrap_CheckM d (h::t') (k - 1) bt` by
   (mp_tac (Q.SPECL [`d`, `h::t'`, `k - 1`, `bt`] CL_inferLamsOut_wrap) >>
    simp []) >> metis_tac []
QED

(* Lean: ConLeche.inferLams_sound  Verify_BinderLoop.lean:428 *)
Theorem CL_inferLams_sound:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (fuel:num) (t:CL_Expr) (k:num) (fvs:CL_Expr list) (stk:CL_Expr list) (FF:num) (res:CL_Expr).
    LENGTH stk = k ==>
    CL_inferLams_CheckM (CL_pureFns mode eager env FF) d fuel t k fvs stk = CL_Except_ok res ==>
    (?(F':num).
       CL_Except_bind (CL_inferTypeCore mode eager env F' (d + k) (CL_Expr_instantiateList t fvs 0)) (\(bt:CL_Expr).
       CL_inferLamsWrap_CheckM d stk (k - 1) bt) =
         CL_Except_ok res)
Proof
  rpt gen_tac >> qid_spec_tac `res` >> qid_spec_tac `FF` >>
  qid_spec_tac `stk` >> qid_spec_tac `fvs` >> qid_spec_tac `k` >>
  qid_spec_tac `t` >> qid_spec_tac `fuel` >> Induct >-
    (simp [CL_inferLams_CheckM_def] >> metis_tac [CL_inferLamsLeaf_sound]) >>
  Cases >> rpt gen_tac >> strip_tac >> disch_tac >>
  qpat_x_assum `CL_inferLams_CheckM _ _ (SUC _) _ _ _ _ = _`
    (assume_tac o SIMP_RULE (srw_ss ()) [CL_inferLams_CheckM_def, LET_THM]) >>
  TRY (qpat_x_assum `CL_inferLamsLeaf_CheckM _ _ _ _ _ _ = _` assume_tac >>
       metis_tac [CL_inferLamsLeaf_sound] >> NO_TAC) >>
  rename1 `?f. CL_Except_bind (CL_inferTypeCore _ _ _ f _
    (CL_Expr_instantiateList (CL_Expr_lam ty body) fvs 0)) _ = _` >>
  qpat_x_assum `CL_Except_bind _ _ = _`
    (strip_assume_tac o SIMP_RULE (srw_ss ())
      [CL_Except_bind_ok, CL_infer_def, CL3_Verify_Knot_2Theory.CL_whnf_def]) >>
  rename1 `CL_whnf mode eager env FF (d + k) tty = CL_Except_ok w` >>
  Cases_on `w` >> fs [] >>
  rename1 `CL_whnf mode eager env FF (d + k) tty = CL_Except_ok (CL_Expr_sort u)` >>
  qpat_x_assum `!t fvs stk FF res. _` (qspecl_then
     [`body`, `CL_Expr_fvar (d + k) (CL_Expr_instantiateList ty fvs 0) :: fvs`,
      `CL_Expr_instantiateList ty fvs 0 :: stk`, `FF`, `res`] mp_tac) >>
  impl_tac >- fs [ADD1] >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss ()) [CL_Except_bind_ok, ADD1]) >>
  rename1 `CL_inferTypeCore mode eager env F' _ _ = CL_Except_ok bt` >>
  qexists_tac `MAX FF F' + 1` >> PURE_REWRITE_TAC [CL_Except_bind_ok] >>
    qexists_tac `CL_Expr_forallE (CL_Expr_instantiateList ty fvs 0)
                          (CL_Expr_abstract1 bt (d + k) 0)` >>
  simp [CL_Expr_instantiateList_def, CL_inferTypeCore_lam_eq] >>
  `FF <= MAX FF F' /\ F' <= MAX FF F'` by (simp [MAX_DEF] >> decide_tac) >>
  `CL_inferTypeCore mode eager env (MAX FF F') (d + k)
     (CL_Expr_instantiateList ty fvs 0) = CL_Except_ok tty`
    by metis_tac [CL_inferTypeCore_mono] >>
  `CL_whnf mode eager env (MAX FF F') (d + k) tty = CL_Except_ok (CL_Expr_sort u)`
    by metis_tac [CL_whnf_mono] >>
  `d + k + 1 = d + (k + 1)` by decide_tac >>
  `CL_inferTypeCore mode eager env (MAX FF F') (d + (k + 1))
     (CL_Expr_instantiateList body
       (CL_Expr_fvar (d + k) (CL_Expr_instantiateList ty fvs 0) :: fvs) 0) =
     CL_Except_ok bt` by (irule CL_inferTypeCore_mono >> qexists_tac `F'` >> gvs []) >>
  `CL_Expr_instantiate1 (CL_Expr_instantiateList body fvs 1)
    (CL_Expr_fvar (d + k) (CL_Expr_instantiateList ty fvs 0)) 0 =
     CL_Expr_instantiateList body
       (CL_Expr_fvar (d + k) (CL_Expr_instantiateList ty fvs 0) :: fvs) 0`
    by simp [CL_Expr_instantiateList_cons] >>
  gvs [CL_okB_bind, CL_inferLamsWrap_CheckM_def]
QED

(* Lean: ConLeche.inferPisWrap_mono  Verify_BinderLoop.lean:492 *)
Theorem CL_inferPisWrap_mono:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (stk:CL_Level list) (j:num) (bt:CL_Expr) (FF:num) (F':num).
    FF <= F' ==>
    (!(res:CL_Expr).
       CL_inferPisWrap_CheckM (CL_pureFns mode eager env FF) env d stk j bt = CL_Except_ok res ==>
       CL_inferPisWrap_CheckM (CL_pureFns mode eager env F') env d stk j bt = CL_Except_ok res)
Proof
  ntac 4 gen_tac >> Induct >>
  simp [CL_inferPisWrap_CheckM_def, CL_ensureSort_def, CL_Except_bind_ok] >>
  metis_tac [CL_ensureSortCore_mono]
QED
