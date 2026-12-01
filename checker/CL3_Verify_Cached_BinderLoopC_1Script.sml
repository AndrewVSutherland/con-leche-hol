Theory CL3_Verify_Cached_BinderLoopC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_StateC CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT3_Cached_CoreC CLT_Kernel_Env
  CLT3_Kernel_FEnv CLT_Kernel_ExprOps CLT_Verify_Shift CL3_Verify_BinderLoop_1 CL3_Verify_BinderLoop_2
  CL3_Verify_Mono_3 CL3_Verify_BinderLoop_3 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4
  CL3_Verify_Fueled_5 CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4
  CL3_Verify_Cached_SimCEff_5 CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_8
  CL3_Verify_Cached_SimCEff_9 CL3_Verify_Cached_SimCEff_10 CL3_Verify_Cached_SimCEff_11
  CL3_Verify_Cached_SimCEff_12 CL3_Verify_Cached_SimCEff_13 CL3_Verify_Cached_SimCEff_14
  CL3_Verify_Cached_SimCEff_15 CL3_Verify_Cached_SimCEff_16 CL3_Verify_Cached_SimCEff_17
  CL3_Verify_Cached_SimCEff_18 CL3_Verify_Cached_SimCEff_19 CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2
  CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
  CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4
  CL3_Verify_Cached_DiscC1_5 CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7 CL3_Verify_Cached_DiscC1_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem binderLoop_abstract_run:
  !mode eager env s0 e d k r s'.
    CL_Cached_CSOK mode eager env s0 /\
    CL_Cached_abstractRangeM e d k s0 = CL_Except_ok (r,s') ==>
    CL_Cached_CSOK mode eager env s' /\ r = CL_Expr_abstractRange e d k 0
Proof
  metis_tac [REWRITE_RULE [CL_Triple_CheckCM_run] CL_Cached_abstractRangeM_spec]
QED

(* Lean: ConLeche.Cached.inferLamsOutC_spec  Verify_Cached_BinderLoopC.lean:46 *)
Theorem CL_Cached_inferLamsOutC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (stk:CL_Expr list) (j:num) (cur:CL_Expr) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    CL_Triple_CheckCM (CL_Cached_inferLamsOutI d stk j cur) (\(s:CL_Cached_CState). s = s0)
      (\(v:CL_Expr) (s':CL_Cached_CState).
         CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs (CL_inferLamsOut_FueledM d stk j cur) v)
Proof
  ntac 4 gen_tac >> Induct_on `stk` >>
  simp [CL_Triple_CheckCM_run, CL_Cached_inferLamsOutI_def,
        CL_inferLamsOut_FueledM_def, CL_StateT_pure_apply,
        CL_StateT_bind_ok, CL_Cached_Runs_pure_eq] >>
  rpt strip_tac >> drule_all binderLoop_abstract_run >> strip_tac >>
  gvs [CL_Triple_CheckCM_run] >> metis_tac []
QED

Theorem binderLoop_lamsOut_run:
  !mode eager env s0 d stk j cur v s'.
    CL_Cached_CSOK mode eager env s0 /\
    CL_Cached_inferLamsOutI d stk j cur s0 = CL_Except_ok (v,s') ==>
    CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs (CL_inferLamsOut_FueledM d stk j cur) v
Proof
  metis_tac [REWRITE_RULE [CL_Triple_CheckCM_run] CL_Cached_inferLamsOutC_spec]
QED

Theorem binderLoop_inst_run:
  !mode eager env s0 e vs r s'.
    CL_Cached_CSOK mode eager env s0 /\
    CL_Cached_instListRevM e vs 0 s0 = CL_Except_ok (r,s') ==>
    CL_Cached_CSOK mode eager env s' /\ r = CL_Expr_instantiateList e (REVERSE vs) 0
Proof
  metis_tac [REWRITE_RULE [CL_Triple_CheckCM_run] CL_Cached_instListRevM_spec]
QED

Theorem binderLoop_infer_run:
  !mode eager env f s0 d i r s'.
    CL_Cached_SSimC mode eager env f /\ CL_Cached_CSOK mode eager env s0 /\
    CL_Expr_WScoped d i /\
    CL_Cached_inferI mode (CL_mkFEnv env) eager f F d i s0 = CL_Except_ok (r,s') ==>
    CL_Cached_CSOK mode eager env s' /\
    CL_Cached_Runs ((CL_fueledFns mode eager env).infer d i) r /\ CL_Expr_WScoped d r
Proof
  metis_tac [REWRITE_RULE [CL_Triple_CheckCM_run] CL_Cached_SSimC_infer_spec]
QED

Theorem binderLoop_whnf_run:
  !mode eager env f s0 d i r s'.
    CL_Cached_SSimC mode eager env f /\ CL_Cached_CSOK mode eager env s0 /\
    CL_Expr_WScoped d i /\
    CL_Cached_whnfI mode (CL_mkFEnv env) eager f d i s0 = CL_Except_ok (r,s') ==>
    CL_Cached_CSOK mode eager env s' /\
    CL_Cached_Runs ((CL_fueledFns mode eager env).whnf d i) r /\ CL_Expr_WScoped d r
Proof
  metis_tac [REWRITE_RULE [CL_Triple_CheckCM_run] CL_Cached_SSimC_whnf_spec]
QED

Theorem binderLoop_core_ok[simp]:
  (!mode eager env d i. CL_FueledM_ok ((CL_fueledFns mode eager env).infer d i)) /\
  (!mode eager env d i. CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d i))
Proof
  simp [CL_FueledM_ok_def, CL_fueledFns_def] >>
  metis_tac [CL_inferTypeCore_mono, CL_whnf_mono]
QED

Theorem binderLoop_lamsOut_ok[simp]:
  !stk d j cur. CL_FueledM_ok (CL_inferLamsOut_FueledM d stk j cur)
Proof
  Induct >> simp [CL_inferLamsOut_FueledM_def, CL_FueledM_ok_pure]
QED

Theorem binderLoop_runs_bind:
  !a x f b.
  CL_FueledM_ok x /\ CL_FueledM_ok (f a) /\
  CL_Cached_Runs x a /\ CL_Cached_Runs (f a) b ==>
  CL_Cached_Runs (CL_FueledM_bind x f) b
Proof
  rw [CL_Cached_Runs_def, CL_FueledM_ok_def] >>
  rename1 `x fuel1 = CL_Except_ok a` >>
  rename1 `f a fuel2 = CL_Except_ok b` >>
  `x (MAX fuel1 fuel2) = CL_Except_ok a` by metis_tac [MAX_LE, LESS_EQ_REFL] >>
  `f a (MAX fuel1 fuel2) = CL_Except_ok b` by metis_tac [MAX_LE, LESS_EQ_REFL] >>
  qexists_tac `MAX fuel1 fuel2` >>
  simp [CL_FueledM_bind_def, CL_Except_bind_simps]
QED

(* Lean: ConLeche.Cached.inferLamsLeafC_spec  Verify_Cached_BinderLoopC.lean:62 *)
Theorem CL_Cached_inferLamsLeafC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (t:CL_Expr) (k:num) (fvs:CL_Expr list) (stk:CL_Expr list) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped (d + k) (CL_Expr_instantiateList t (REVERSE fvs) 0) ==>
       CL_Triple_CheckCM (CL_Cached_inferLamsLeafI mode (CL_mkFEnv env) eager f F d t k fvs stk)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_inferLamsLeaf_FueledM (CL_fueledFns mode eager env) d t k (REVERSE fvs) stk)
              v))
Proof
  simp [CL_Triple_CheckCM_run, Once CL_Cached_inferLamsLeafI_def,
        CL_inferLamsLeaf_FueledM_def, CL_StateT_bind_ok] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  drule_all binderLoop_inst_run >> strip_tac >> gvs [] >>
  drule_all binderLoop_infer_run >> strip_tac >>
  rename1 `CL_Cached_inferI _ _ _ _ _ _ _ _ = CL_Except_ok (bt,_)` >>
  drule_all binderLoop_abstract_run >> strip_tac >> gvs [] >>
  drule_all binderLoop_lamsOut_run >> strip_tac >>
  simp [] >> irule binderLoop_runs_bind >> simp [] >> qexists_tac `bt` >> simp []
QED

Theorem binderLoop_lamsLeaf_ok[simp]:
  !mode eager env d t k fvs stk.
    CL_FueledM_ok (CL_inferLamsLeaf_FueledM (CL_fueledFns mode eager env) d t k fvs stk)
Proof
  simp [CL_inferLamsLeaf_FueledM_def] >> rpt gen_tac >>
  irule CL_FueledM_ok_bind >> simp []
QED

Theorem binderLoop_lams_ok[simp]:
  !fuel mode eager env d t k fvs stk.
    CL_FueledM_ok (CL_inferLams_FueledM (CL_fueledFns mode eager env) d fuel t k fvs stk)
Proof
  Induct >> simp [Once CL_inferLams_FueledM_def] >> rpt gen_tac >>
  Cases_on `t` >> simp [Once CL_inferLams_FueledM_def] >>
  irule CL_FueledM_ok_bind >> simp [] >> gen_tac >>
  irule CL_FueledM_ok_bind >> simp [] >>
  Cases >> simp [CL_FueledM_ok_throw]
QED

(* Lean: ConLeche.Cached.inferLamsC_spec  Verify_Cached_BinderLoopC.lean:73 *)
Theorem CL_Cached_inferLamsC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (fuel:num) (t:CL_Expr) (k:num) (fvs:CL_Expr list) (stk:CL_Expr list) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped (d + k) (CL_Expr_instantiateList t (REVERSE fvs) 0) ==>
       CL_Triple_CheckCM (CL_Cached_inferLamsI mode (CL_mkFEnv env) eager f F d fuel t k fvs stk)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_inferLams_FueledM (CL_fueledFns mode eager env) d fuel t k (REVERSE fvs) stk)
              v))
Proof
  ntac 4 gen_tac >> disch_tac >> gen_tac >> Induct_on `fuel` >-
    (simp [Once CL_Cached_inferLamsI_def, Once CL_inferLams_FueledM_def] >>
     metis_tac [CL_Cached_inferLamsLeafC_spec]) >>
  gen_tac >> Cases_on `t` >>
  simp [Once CL_Cached_inferLamsI_def, Once CL_inferLams_FueledM_def] >>
  simp [CL_Triple_CheckCM_run, CL_StateT_bind_ok, CL_Cached_instList_lam_eq,
        CL_Cached_wscoped_lam_eq] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  TRY (qpat_assum `CL_Cached_inferLamsLeafI _ _ _ _ _ _ _ _ _ _ _ = _`
    (K (metis_tac [REWRITE_RULE [CL_Triple_CheckCM_run] CL_Cached_inferLamsLeafC_spec]))) >>
  drule_all binderLoop_inst_run >> strip_tac >> gvs [] >>
  rename1 `CL_Expr_instantiateList ty (REVERSE fvs) 0` >>
  qabbrev_tac `tyo = CL_Expr_instantiateList ty (REVERSE fvs) 0` >>
  drule_all binderLoop_infer_run >> strip_tac >>
  rename1 `CL_Cached_inferI _ _ _ _ _ _ _ _ = CL_Except_ok (bt,_)` >>
  drule_all binderLoop_whnf_run >> strip_tac >>
  rename1 `CL_Cached_whnfI _ _ _ _ _ _ _ = CL_Except_ok (w,_)` >>
  Cases_on `w` >> gvs [CL_StateT_throw_apply, CL_StateT_bind_ok, CL_StateT_pure_apply,
                       CL_Triple_CheckCM_run, CL_Cached_toListRev_push] >>
  rename1 `CL_Cached_whnfI _ _ _ _ _ _ _ = CL_Except_ok (CL_Expr_sort u,st)` >>
  rename1 `CL_Expr_instantiateList body (REVERSE fvs) 1` >>
  `CL_Expr_WScoped (d + (k + 1))
     (CL_Expr_instantiateList body (CL_Expr_fvar (d + k) tyo :: REVERSE fvs) 0)` by
    (qspecl_then [`d+k`, `d+(k+1)`, `tyo`, `body`, `REVERSE fvs`] mp_tac
       CL_Cached_wscoped_open_binder >> ASM_REWRITE_TAC [ADD_ASSOC]) >>
  qpat_x_assum `!t k fvs stk s0. _`
    (qspecl_then [`body`, `k+1`, `SNOC (CL_Expr_fvar (d+k) tyo) fvs`,
                   `tyo::stk`, `st`] mp_tac) >>
  simp [CL_Cached_toListRev_push] >>
  strip_tac >>
  simp [] >> irule binderLoop_runs_bind >> simp [] >> qexists_tac `bt` >> simp [] >>
  conj_tac >-
    (irule CL_FueledM_ok_bind >> simp [] >> Cases >> simp [CL_FueledM_ok_throw]) >>
  irule binderLoop_runs_bind >> simp [] >>
  qexists_tac `CL_Expr_sort u` >> simp []
QED

(* Lean: ConLeche.Cached.inferPisOutC_spec  Verify_Cached_BinderLoopC.lean:94 *)
Theorem CL_Cached_inferPisOutC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (stk:CL_Level list) (v:CL_Level) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    CL_Triple_CheckCM (CL_Cached_inferPisOutI stk v) (\(s:CL_Cached_CState). s = s0)
      (\(r:CL_Level) (s':CL_Cached_CState).
         CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs (CL_inferPisOut_FueledM stk v) r)
Proof
  ntac 3 gen_tac >> Induct_on `stk` >>
  simp [CL_Triple_CheckCM_run, CL_Cached_inferPisOutI_def,
        CL_inferPisOut_FueledM_def, CL_StateT_pure_apply,
        CL_StateT_bind_ok, CL_Cached_Runs_pure_eq] >>
  fs [CL_Triple_CheckCM_run] >> metis_tac []
QED

Theorem binderLoop_pisOut_run:
  !mode eager env s0 stk u v s'.
    CL_Cached_CSOK mode eager env s0 /\
    CL_Cached_inferPisOutI stk u s0 = CL_Except_ok (v,s') ==>
    CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs (CL_inferPisOut_FueledM stk u) v
Proof
  metis_tac [REWRITE_RULE [CL_Triple_CheckCM_run] CL_Cached_inferPisOutC_spec]
QED

Theorem binderLoop_pisOut_ok[simp]:
  !stk v. CL_FueledM_ok (CL_inferPisOut_FueledM stk v)
Proof
  Induct >> simp [CL_inferPisOut_FueledM_def, CL_FueledM_ok_pure]
QED

(* Lean: ConLeche.Cached.inferPisLeafC_spec  Verify_Cached_BinderLoopC.lean:108 *)
Theorem CL_Cached_inferPisLeafC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (t:CL_Expr) (k:num) (fvs:CL_Expr list) (stk:CL_Level list) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped (d + k) (CL_Expr_instantiateList t (REVERSE fvs) 0) ==>
       CL_Triple_CheckCM (CL_Cached_inferPisLeafI mode (CL_mkFEnv env) eager f F d t k fvs stk)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_inferPisLeaf_FueledM (CL_fueledFns mode eager env) d t k (REVERSE fvs) stk) v))
Proof
  simp [CL_Triple_CheckCM_run, Once CL_Cached_inferPisLeafI_def,
        CL_inferPisLeaf_FueledM_def, CL_StateT_bind_ok] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  drule_all binderLoop_inst_run >> strip_tac >> gvs [] >>
  drule_all binderLoop_infer_run >> strip_tac >>
  rename1 `CL_Cached_inferI _ _ _ _ _ _ _ _ = CL_Except_ok (bt,_)` >>
  drule_all binderLoop_whnf_run >> strip_tac >>
  rename1 `CL_Cached_whnfI _ _ _ _ _ _ _ = CL_Except_ok (w,_)` >>
  Cases_on `w` >> gvs [CL_StateT_throw_apply, CL_StateT_bind_ok,
                        CL_StateT_pure_apply] >>
  rpt (qpat_x_assum `?x. _` strip_assume_tac) >> gvs [] >>
  rename1 `CL_Cached_inferPisOutI _ u _ = CL_Except_ok (iv,_)` >>
  drule_all binderLoop_pisOut_run >> strip_tac >>
  simp [] >> irule binderLoop_runs_bind >> simp [] >> qexists_tac `bt` >> simp [] >> conj_tac >-
    (irule CL_FueledM_ok_bind >> simp [CL_FueledM_ok_pure, CL_FueledM_ok_throw] >>
     Cases >> simp [CL_FueledM_ok_pure, CL_FueledM_ok_throw] >>
     irule CL_FueledM_ok_bind >> simp [CL_FueledM_ok_pure]) >>
  irule binderLoop_runs_bind >> simp [] >>
  qexists_tac `CL_Expr_sort u` >> simp [] >> conj_tac >-
    (irule CL_FueledM_ok_bind >> simp [CL_FueledM_ok_pure]) >>
  irule binderLoop_runs_bind >> simp [CL_FueledM_ok_pure, CL_Cached_Runs_pure_eq]
QED

Theorem binderLoop_pisLeaf_ok[simp]:
  !mode eager env d t k fvs stk.
    CL_FueledM_ok (CL_inferPisLeaf_FueledM (CL_fueledFns mode eager env) d t k fvs stk)
Proof
  simp [CL_inferPisLeaf_FueledM_def] >> rpt gen_tac >>
  irule CL_FueledM_ok_bind >> simp [] >> gen_tac >>
  irule CL_FueledM_ok_bind >> simp [] >>
  Cases >> simp [CL_FueledM_ok_throw] >>
  irule CL_FueledM_ok_bind >> simp [CL_FueledM_ok_pure]
QED

Theorem binderLoop_pis_ok[simp]:
  !fuel mode eager env d t k fvs stk.
    CL_FueledM_ok (CL_inferPis_FueledM (CL_fueledFns mode eager env) d fuel t k fvs stk)
Proof
  Induct >> simp [Once CL_inferPis_FueledM_def] >> rpt gen_tac >>
  Cases_on `t` >> simp [Once CL_inferPis_FueledM_def] >>
  irule CL_FueledM_ok_bind >> simp [] >> gen_tac >>
  irule CL_FueledM_ok_bind >> simp [] >>
  Cases >> simp [CL_FueledM_ok_throw]
QED

(* Lean: ConLeche.Cached.inferPisC_spec  Verify_Cached_BinderLoopC.lean:118 *)
Theorem CL_Cached_inferPisC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (fuel:num) (t:CL_Expr) (k:num) (fvs:CL_Expr list) (stk:CL_Level list) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped (d + k) (CL_Expr_instantiateList t (REVERSE fvs) 0) ==>
       CL_Triple_CheckCM (CL_Cached_inferPisI mode (CL_mkFEnv env) eager f F d fuel t k fvs stk)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_inferPis_FueledM (CL_fueledFns mode eager env) d fuel t k (REVERSE fvs) stk)
              v))
Proof
  ntac 4 gen_tac >> disch_tac >> gen_tac >> Induct_on `fuel` >-
    (simp [Once CL_Cached_inferPisI_def, Once CL_inferPis_FueledM_def] >>
     metis_tac [CL_Cached_inferPisLeafC_spec]) >>
  gen_tac >> Cases_on `t` >>
  simp [Once CL_Cached_inferPisI_def, Once CL_inferPis_FueledM_def] >>
  simp [CL_Triple_CheckCM_run, CL_StateT_bind_ok, CL_Cached_instList_forallE_eq,
        CL_Cached_wscoped_forallE_eq] >>
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  TRY (qpat_assum `CL_Cached_inferPisLeafI _ _ _ _ _ _ _ _ _ _ _ = _`
    (K (metis_tac [REWRITE_RULE [CL_Triple_CheckCM_run] CL_Cached_inferPisLeafC_spec]))) >>
  drule_all binderLoop_inst_run >> strip_tac >> gvs [] >>
  rename1 `CL_Expr_instantiateList ty (REVERSE fvs) 0` >>
  qabbrev_tac `tyo = CL_Expr_instantiateList ty (REVERSE fvs) 0` >>
  drule_all binderLoop_infer_run >> strip_tac >>
  rename1 `CL_Cached_inferI _ _ _ _ _ _ _ _ = CL_Except_ok (bt,_)` >>
  drule_all binderLoop_whnf_run >> strip_tac >>
  rename1 `CL_Cached_whnfI _ _ _ _ _ _ _ = CL_Except_ok (w,_)` >>
  Cases_on `w` >> gvs [CL_StateT_throw_apply, CL_StateT_bind_ok, CL_StateT_pure_apply,
                       CL_Triple_CheckCM_run, CL_Cached_toListRev_push] >>
  rename1 `CL_Cached_whnfI _ _ _ _ _ _ _ = CL_Except_ok (CL_Expr_sort u,st)` >>
  rename1 `CL_Expr_instantiateList body (REVERSE fvs) 1` >>
  `CL_Expr_WScoped (d + (k + 1))
     (CL_Expr_instantiateList body (CL_Expr_fvar (d + k) tyo :: REVERSE fvs) 0)` by
    (qspecl_then [`d+k`, `d+(k+1)`, `tyo`, `body`, `REVERSE fvs`] mp_tac
       CL_Cached_wscoped_open_binder >> ASM_REWRITE_TAC [ADD_ASSOC]) >>
  qpat_x_assum `!t k fvs stk s0. _`
    (qspecl_then [`body`, `k+1`, `SNOC (CL_Expr_fvar (d+k) tyo) fvs`,
                   `u::stk`, `st`] mp_tac) >>
  simp [CL_Cached_toListRev_push] >>
  strip_tac >>
  simp [] >> irule binderLoop_runs_bind >> simp [] >> qexists_tac `bt` >> simp [] >>
  conj_tac >-
    (irule CL_FueledM_ok_bind >> simp [] >> Cases >> simp [CL_FueledM_ok_throw]) >>
  irule binderLoop_runs_bind >> simp [] >>
  qexists_tac `CL_Expr_sort u` >> simp []
QED
