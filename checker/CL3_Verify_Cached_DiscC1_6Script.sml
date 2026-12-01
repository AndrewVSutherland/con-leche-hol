Theory CL3_Verify_Cached_DiscC1_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_CoreC CLT3_Kernel_Error CLT3_Cached_StateC CL_Kernel_ExprOps_1 CLT_Kernel_Expr CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT_Kernel_ExprOps CLT_Kernel_Env CLT_Verify_Shift CLT_Kernel_CoreDefs CLT3_Cached_ExprOpsC
  CLT_Kernel_Name CLT_Kernel_Level CL_Verify_StrLitExpr_1 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimCEff_1
  CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_3 CL3_Verify_Cached_SimCEff_4
  CL3_Verify_Cached_SimCEff_5 CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_7
  CL3_Verify_Cached_SimCEff_8 CL3_Verify_Cached_SimCEff_9 CL3_Verify_Cached_SimCEff_10
  CL3_Verify_Cached_SimCEff_11 CL3_Verify_Cached_SimCEff_12 CL3_Verify_Cached_SimCEff_13
  CL3_Verify_Cached_SimCEff_14 CL3_Verify_Cached_SimCEff_15 CL3_Verify_Cached_SimCEff_16
  CL3_Verify_Cached_SimCEff_17 CL3_Verify_Cached_SimCEff_18 CL3_Verify_Cached_SimCEff_19 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3
  CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_EnvBound_1
  CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4
  CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8
  CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12
  CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16
  CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20
  CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
  CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8
  CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12
  CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16
  CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4
  CL3_Verify_Cached_DiscC1_5 CL3_Verify_Mono_2 CL3_Verify_Mono_3 CL3_Verify_PairM_1 CL_Verify_Shift_1 CL_Verify_InferLemmas_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: added instances of ConLeche.Cached.iotaCertsFull_instList_cons *)
Theorem CL_Cached_iotaCertsFull_instList_cons_FueledM:
  !(r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (d:num) (ty:CL_Expr) (acc:CL_Expr list) (a:CL_Expr) (rest:CL_Expr list).
       CL_iotaCertsFull_FueledM r env d (CL_Expr_instantiateList ty acc 0) (a :: rest) =
         (case (ty, acc) of
            (CL_Expr_forallE dom body, (acc1:CL_Expr list)) =>
                CL_FueledM_bind (r.infer d a)
                  (\(ta:CL_Expr).
                     CL_FueledM_bind (r.defeq d ta (CL_Expr_instantiateList dom acc1 0))
                       (\(c:bool).
                          if c then
                            CL_iotaCertsFull_FueledM r env d (CL_Expr_instantiateList body (a :: acc1) 0)
                              rest
                          else
                            CL_FueledM_pure F))
          | (CL_Expr_bvar _, []) => CL_FueledM_pure F
          | (CL_Expr_bvar k, (head:CL_Expr) :: (tail:CL_Expr list)) =>
                CL_iotaCertsFull_FueledM r env d (CL_Expr_instantiateList (CL_Expr_bvar k) (head :: tail) 0)
                  (a :: rest)
          | (_, _) => CL_FueledM_pure F))
Proof
  rpt (gen_tac ORELSE DISCH_THEN strip_assume_tac) >> Cases_on ‘ty’ >> simp [] >>
  TRY (Cases_on ‘acc’ >> simp [CL_Expr_instantiateList_nil, CL_iotaCertsFull_FueledM_def] >> NO_TAC) >>
  simp [CL_Expr_instantiateList_def, CL_iotaCertsFull_FueledM_def,
        SIMP_RULE (srw_ss()) [] (Q.SPECL [‘vs’,‘e’,‘v’,‘0’] CL_Expr_instantiateList_cons)]
QED

Theorem CL_Cached_iotaCertsFull_instList_cons_PairM:
  !(r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (d:num) (ty:CL_Expr) (acc:CL_Expr list) (a:CL_Expr) (rest:CL_Expr list).
       CL_iotaCertsFull_PairM r env d (CL_Expr_instantiateList ty acc 0) (a :: rest) =
         (case (ty, acc) of
            (CL_Expr_forallE dom body, (acc1:CL_Expr list)) =>
                CL_PairM_bind (r.infer d a)
                  (\(ta:CL_Expr).
                     CL_PairM_bind (r.defeq d ta (CL_Expr_instantiateList dom acc1 0))
                       (\(c:bool).
                          if c then
                            CL_iotaCertsFull_PairM r env d (CL_Expr_instantiateList body (a :: acc1) 0) rest
                          else
                            CL_PairM_pure F))
          | (CL_Expr_bvar _, []) => CL_PairM_pure F
          | (CL_Expr_bvar k, (head:CL_Expr) :: (tail:CL_Expr list)) =>
                CL_iotaCertsFull_PairM r env d (CL_Expr_instantiateList (CL_Expr_bvar k) (head :: tail) 0)
                  (a :: rest)
          | (_, _) => CL_PairM_pure F))
Proof
  rpt (gen_tac ORELSE DISCH_THEN strip_assume_tac) >> Cases_on ‘ty’ >> simp [] >>
  TRY (Cases_on ‘acc’ >> simp [CL_Expr_instantiateList_nil, CL_iotaCertsFull_PairM_def] >> NO_TAC) >>
  simp [CL_Expr_instantiateList_def, CL_iotaCertsFull_PairM_def,
        SIMP_RULE (srw_ss()) [] (Q.SPECL [‘vs’,‘e’,‘v’,‘0’] CL_Expr_instantiateList_cons)]
QED

Theorem DiscC1_fueledFns_ok:
  (!(c:bool) d i. CL_FueledM_ok ((CL_fueledFns mode eager env).whnfCore c d i)) /\
  (!d i. CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d i)) /\
  (!d i. CL_FueledM_ok ((CL_fueledFns mode eager env).infer d i)) /\
  (!d i j. CL_FueledM_ok ((CL_fueledFns mode eager env).defeq d i j)) /\
  (!d i j. CL_FueledM_ok ((CL_fueledFns mode eager env).defeqE d i j)) /\
  (!d i. CL_FueledM_ok ((CL_fueledFns mode eager env).inferIO d i))
Proof
  simp [CL_FueledM_ok_def, CL_fueledFns_def] >> rpt conj_tac >|
  [metis_tac [CL_whnfCore_mono], metis_tac [CL_whnf_mono],
   metis_tac [CL_inferTypeCore_mono], metis_tac [CL_isDefEqCore_mono],
   rpt (gen_tac ORELSE DISCH_THEN strip_assume_tac) >> drule CL_pureFns_mono >>
     disch_then (qspecl_then [‘mode’, ‘eager’, ‘env’] mp_tac) >>
     simp [CL_FnsRefines_def, CL_FnsRel_PairM_def, CL_PairM_ok_def] >> metis_tac [],
   metis_tac [CL_inferTypeIO_mono]]
QED

Theorem DiscC1_iotaCertsFull_ok:
  !args ty. CL_FueledM_ok
    (CL_iotaCertsFull_FueledM (CL_fueledFns mode eager env) env d ty args)
Proof
  Induct >> Cases_on ‘ty’ >> simp [CL_iotaCertsFull_FueledM_def, CL_FueledM_ok_pure] >>
  rpt (gen_tac ORELSE DISCH_THEN strip_assume_tac) >> irule CL_FueledM_ok_bind >> simp [DiscC1_fueledFns_ok] >>
  gen_tac >> irule CL_FueledM_ok_bind >> simp [DiscC1_fueledFns_ok] >>
  Cases >> simp [CL_FueledM_ok_pure]
QED

(* Lean: ConLeche.Cached.iotaCertsFullCAux_spec  Verify_Cached_DiscC1.lean:267 *)
Theorem CL_Cached_iotaCertsFullCAux_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (args:CL_Expr list) (ty:CL_Expr) (acc:CL_Expr list) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d (CL_Expr_instantiateList ty acc 0) ==>
       CL_Cached_AllWS d args ==>
       CL_Triple_CheckCM (CL_Cached_iotaCertsFullIAux mode (CL_mkFEnv env) eager f d ty acc args)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs
              (CL_iotaCertsFull_FueledM (CL_fueledFns mode eager env) env d
                 (CL_Expr_instantiateList ty acc 0)
                 args)
              v))
Proof
  simp [CL_Cached_triple_iff_run] >> ntac 4 gen_tac >> strip_tac >> gen_tac >>
  Induct_on ‘args’ >-
    (simp [Once CL_Cached_iotaCertsFullIAux_def, CL_StateT_pure_apply,
           CL_iotaCertsFull_FueledM_def, CL_Cached_Runs_pure_eq]) >>
  gen_tac >> rename1 ‘a :: rest’ >> measureInduct_on ‘LENGTH acc’ >>
  simp [CL_Cached_AllWS_cons_eq] >> rpt (gen_tac ORELSE DISCH_THEN strip_assume_tac) >>
  qpat_x_assum ‘CL_Cached_iotaCertsFullIAux _ _ _ _ _ _ _ _ _ = _’ mp_tac >>
  ONCE_REWRITE_TAC [MATCH_MP CL_Cached_iotaCertsFull_instList_cons_FueledM DiscC1_fueledFns_ok] >>
  Cases_on ‘ty’ >> simp [Once CL_Cached_iotaCertsFullIAux_def,
                       CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  TRY (rpt (gen_tac ORELSE DISCH_THEN strip_assume_tac) >> gvs [] >> NO_TAC) >-
   (Cases_on ‘acc’ >> simp [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq, CL_StateT_bind_ok] >>
    rpt (gen_tac ORELSE DISCH_THEN strip_assume_tac) >> gvs [] >>
    rename1 ‘CL_Cached_instListM (CL_Expr_bvar k) (h::t) 0 s0 = CL_Except_ok (ty1,s1)’ >>
    qspecl_then [‘mode’,‘eager’,‘env’,‘s0’] mp_tac
      (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_def] CL_Cached_instListM_spec) >>
    impl_tac >- (first_assum ACCEPT_TAC) >>
    disch_then (qspecl_then [‘CL_Expr_bvar k’,‘h::t’,‘0’,‘ty1’,‘s1’] mp_tac) >>
    simp [] >> strip_tac >>
    qpat_x_assum ‘!acc1. LENGTH acc1 < _ ==> _’ (qspec_then ‘[]’ mp_tac) >>
    simp [] >> disch_then (qspecl_then [‘ty1’,‘s1’] mp_tac) >>
    simp [CL_Expr_instantiateList_nil, CL_Cached_AllWS_cons_eq] >>
    disch_then (qspecl_then [‘v’,‘s'’] mp_tac) >> simp []) >>
  simp [CL_StateT_bind_ok] >> rpt (gen_tac ORELSE DISCH_THEN strip_assume_tac) >>
  rename1 ‘CL_Cached_instListM dom acc 0 s0 = CL_Except_ok (dom1,s1)’ >>
  rename1 ‘CL_Expr_instantiateList (CL_Expr_forallE dom body) acc 0’ >>
  rename1 ‘CL_Cached_inferI _ _ _ _ F d a s1 = CL_Except_ok (ta,s2)’ >>
  rename1 ‘CL_Cached_defeqI _ _ _ _ d ta dom1 s2 = CL_Except_ok (c,s3)’ >>
  qspecl_then [‘mode’,‘eager’,‘env’,‘s0’] mp_tac
    (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_def] CL_Cached_instListM_spec) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [‘dom’,‘acc’,‘0’,‘dom1’,‘s1’] mp_tac) >>
  simp [] >> strip_tac >>
  fs [CL_Cached_instList_forallE_eq, CL_Cached_wscoped_forallE_eq] >>
  qspecl_then [‘mode’,‘eager’,‘env’,‘f’] mp_tac
    (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_def] CL_Cached_SSimC_infer_spec) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [‘s1’,‘d’,‘a’] mp_tac) >>
  rpt (impl_tac >- (first_assum ACCEPT_TAC)) >>
  disch_then (qspecl_then [‘ta’,‘s2’] mp_tac) >>
  simp [] >> strip_tac >>
  qspecl_then [‘mode’,‘eager’,‘env’,‘f’] mp_tac
    (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_def] CL_Cached_SSimC_defeq_spec) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [‘s2’,‘d’,‘ta’,‘CL_Expr_instantiateList dom acc 0’] mp_tac) >>
  rpt (impl_tac >- (first_assum ACCEPT_TAC)) >>
  disch_then (qspecl_then [‘c’,‘s3’] mp_tac) >> simp [] >> strip_tac >>
  ‘CL_Cached_CSOK mode eager env s' /\
   CL_Cached_Runs (if c then CL_iotaCertsFull_FueledM (CL_fueledFns mode eager env) env d
                       (CL_Expr_instantiateList body (a::acc) 0) rest else CL_FueledM_pure F) v’ by
   (Cases_on ‘c’ >> gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
    qpat_x_assum ‘!ty acc s0. _’ (qspecl_then [‘body’,‘a::acc’,‘s3’] mp_tac) >>
    simp [CL_Expr_instantiateList_cons, CL_Expr_WScoped_instantiate1_gen] >>
    disch_then (qspecl_then [‘v’,‘s'’] mp_tac) >> simp []) >>
  simp [] >> irule CL_Cached_Runs_bind >> simp [DiscC1_fueledFns_ok] >>
  conj_tac >-
    (gen_tac >> irule CL_FueledM_ok_bind >> simp [DiscC1_fueledFns_ok] >>
     Cases >> simp [DiscC1_iotaCertsFull_ok, CL_FueledM_ok_pure]) >>
  qexists_tac ‘ta’ >> simp [] >>
  irule CL_Cached_Runs_bind >> simp [DiscC1_fueledFns_ok] >>
  conj_tac >- (Cases >> simp [DiscC1_iotaCertsFull_ok, CL_FueledM_ok_pure]) >>
  qexists_tac ‘c’ >> simp []
QED

(* Lean: ConLeche.Cached.iotaCertsFullC_spec  Verify_Cached_DiscC1.lean:294 *)
Theorem CL_Cached_iotaCertsFullC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (args:CL_Expr list) (ty:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d ty ==>
       CL_Cached_AllWS d args ==>
       CL_Triple_CheckCM (CL_Cached_iotaCertsFullI mode (CL_mkFEnv env) eager f d ty args)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_iotaCertsFull_FueledM (CL_fueledFns mode eager env) env d ty args) v))
Proof
  simp [Once CL_Cached_iotaCertsFullI_def] >> rpt (gen_tac ORELSE DISCH_THEN strip_assume_tac) >>
  drule CL_Cached_iotaCertsFullCAux_spec >>
  disch_then (qspecl_then [‘d’, ‘args’, ‘ty’, ‘[]’, ‘s0’] mp_tac) >>
  simp [CL_Expr_instantiateList_nil]
QED

(* Lean: ConLeche.Cached.ensureSortC_spec  Verify_Cached_DiscC1.lean:309 *)
Theorem CL_Cached_ensureSortC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (i:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM (CL_Cached_ensureSortI mode (CL_mkFEnv env) eager f d i)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Level) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_ensureSort_FueledM (CL_fueledFns mode eager env) env d i) v))
Proof
  simp [CL_Triple_CheckCM_def, Once CL_Cached_ensureSortI_def, CL_StateT_bind_ok] >>
  rpt (gen_tac ORELSE DISCH_THEN strip_assume_tac) >>
  rename1 ‘CL_Cached_whnfI _ _ _ _ _ _ _ = CL_Except_ok (w,s1)’ >>
  qspecl_then [‘mode’, ‘eager’, ‘env’, ‘f’] mp_tac
    (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_def] CL_Cached_SSimC_whnf_spec) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [‘s0’, ‘d’, ‘i’] mp_tac) >>
  rpt (impl_tac >- (first_assum ACCEPT_TAC)) >>
  disch_then (qspecl_then [‘w’, ‘s1’] mp_tac) >>
  simp [] >> strip_tac >>
  Cases_on ‘w’ >> gvs [CL_StateT_throw_apply, CL_StateT_pure_apply] >>
  fs [CL_ensureSort_FueledM_def, CL_Cached_Runs_def, CL_FueledM_bind_def,
      CL_FueledM_pure_def, CL_Except_bind_ok] >>
  rename1 ‘_ FF = CL_Except_ok (CL_Expr_sort u)’ >>
  qexistsl_tac [‘FF’, ‘CL_Expr_sort u’] >> simp []
QED

(* Lean: ConLeche.Cached.litToCtorIfNatC_spec  Verify_Cached_DiscC1.lean:318 *)
Theorem CL_Cached_litToCtorIfNatC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    (!(i:CL_Expr).
       CL_Triple_CheckCM (CL_Cached_litToCtorIfNatI (CL_mkFEnv env) i) (\(s:CL_Cached_CState). s = s0)
         (\(r:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\ r = CL_litToCtorIfNat env i))
Proof
  simp [CL_Cached_triple_iff_run] >> rpt (gen_tac ORELSE DISCH_THEN strip_assume_tac) >> Cases_on ‘i’ >>
  gvs [CL_Cached_litToCtorIfNatI_def, CL_litToCtorIfNat_def, CL_StateT_pure_apply] >>
  rename1 ‘CL_Expr_lit l’ >> Cases_on ‘l’ >>
  gvs [CL_Cached_litToCtorIfNatI_def, CL_litToCtorIfNat_def, CL_mkFEnv_natLit,
       CL_StateT_if_apply, CL_StateT_pure_apply, AllCaseEqs()]
QED

(* Lean: ConLeche.Cached.unfoldDefinitionC_spec  Verify_Cached_DiscC1.lean:325 *)
Theorem CL_Cached_unfoldDefinitionC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (s0:CL_Cached_CState).
    CL_Cached_CSOK mode eager env s0 ==>
    (!(i:CL_Expr).
       CL_Triple_CheckCM (CL_Cached_unfoldDefinitionI (CL_mkFEnv env) i) (\(s:CL_Cached_CState). s = s0)
         (\(oo:CL_Expr option) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\ oo = CL_unfoldDefinition env i))
Proof
  simp [CL_Cached_triple_iff_run, CL_Cached_unfoldDefinitionI_def,
      CL_unfoldDefinition_def, CL_StateT_bind_pure, CL_mkFEnv_findQ] >>
  rpt (gen_tac ORELSE DISCH_THEN strip_assume_tac) >>
  Cases_on ‘CL_Expr_getAppFn i’ >> gvs [CL_StateT_pure_apply] >>
  rename1 ‘CL_Expr_const n us’ >> Cases_on ‘CL_Env_findQ env n’ >>
  gvs [CL_StateT_pure_apply] >> Cases_on ‘x’ >> gvs [CL_StateT_pure_apply] >>
  IF_CASES_TAC >>
  gvs [CL_Cached_mkAppNM_def, CL_StateT_bind_pure, CL_StateT_pure_apply,
       CL_Expr_getAppArgsC_spec, Once CL_StateT_bind_ok] >>
  rename1 ‘CL_Cached_constValAtM _ n n us s0 = CL_Except_ok (vv,s')’ >>
  qspecl_then [‘mode’,‘eager’,‘env’,‘s0’] mp_tac
    (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_def] CL_Cached_constValAtM_spec) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [‘n’,‘n’,‘us’,‘vv’,‘s'’] mp_tac) >>
  simp [CL_Cached_constValAtQ_def] >> fs []
QED

(* Lean: ConLeche.Cached.litMajorToCtorC_spec  Verify_Cached_DiscC1.lean:338 *)
Theorem CL_Cached_litMajorToCtorC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (i:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM (CL_Cached_litMajorToCtorI mode (CL_mkFEnv env) eager f d i)
         (\(s:CL_Cached_CState). s = s0)
         (\(r:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_litMajorToCtor_FueledM (CL_fueledFns mode eager env) env d i) r /\
            CL_Expr_WScoped d r))
Proof
  simp [CL_Triple_CheckCM_def, Once CL_Cached_litMajorToCtorI_def] >>
  rpt (gen_tac ORELSE DISCH_THEN strip_assume_tac) >>
  Cases_on ‘i’ >> gvs [CL_litMajorToCtor_FueledM_def, CL_StateT_pure_apply, CL_Cached_Runs_pure_eq, CL_Cached_litToCtorIfNatI_def, CL_litToCtorIfNat_def] >>
  rename1 ‘CL_Expr_lit l’ >> Cases_on ‘l’ >>
  gvs [CL_litMajorToCtor_FueledM_def, CL_mkFEnv_strLit, CL_StateT_bind_pure, CL_StateT_pure_apply,
       CL_Cached_Runs_pure_eq, CL_Cached_litToCtorIfNatI_def, CL_litToCtorIfNat_def] >>
  TRY (Cases_on ‘CL_natLitStored env’ >>
       gvs [CL_mkFEnv_natLit, CL_StateT_pure_apply, CL_litToCtorIfNat_WScoped,
            CL_Expr_WScoped_def, CL_Verify_InferLemmas_2Theory.CL_natLitToConstructor_WScoped] >> NO_TAC) >>
  Cases_on ‘CL_strLitStored env’ >>
  gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  rename1 ‘CL_Cached_whnfI _ _ _ _ _ (CL_strLitToConstructor st) _ = _’ >>
  qspecl_then [‘mode’, ‘eager’, ‘env’, ‘f’] mp_tac
    (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_def] CL_Cached_SSimC_whnf_spec) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [‘s0’, ‘d’, ‘CL_strLitToConstructor st’] mp_tac) >>
  simp [CL_strLitToConstructor_WScoped] >> metis_tac []
QED

(* Lean: ConLeche.Cached.projLitToCtorC_spec  Verify_Cached_DiscC1.lean:349 *)
Theorem CL_Cached_projLitToCtorC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (i:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM (CL_Cached_projLitToCtorI mode (CL_mkFEnv env) eager f d i)
         (\(s:CL_Cached_CState). s = s0)
         (\(r:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_projLitToCtor_FueledM (CL_fueledFns mode eager env) env d i) r /\
            CL_Expr_WScoped d r))
Proof
  simp [CL_Triple_CheckCM_def, Once CL_Cached_projLitToCtorI_def] >>
  rpt (gen_tac ORELSE DISCH_THEN strip_assume_tac) >>
  Cases_on ‘i’ >> gvs [CL_projLitToCtor_FueledM_def, CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  rename1 ‘CL_Expr_lit l’ >> Cases_on ‘l’ >>
  gvs [CL_projLitToCtor_FueledM_def, CL_mkFEnv_strLit, CL_StateT_bind_pure, CL_StateT_pure_apply,
       CL_Cached_Runs_pure_eq] >>
  Cases_on ‘CL_strLitStored env’ >>
  gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  rename1 ‘CL_Cached_whnfI _ _ _ _ _ (CL_strLitToConstructor st) _ = _’ >>
  qspecl_then [‘mode’, ‘eager’, ‘env’, ‘f’] mp_tac
    (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_def] CL_Cached_SSimC_whnf_spec) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [‘s0’, ‘d’, ‘CL_strLitToConstructor st’] mp_tac) >>
  simp [CL_strLitToConstructor_WScoped] >> metis_tac []
QED

(* Lean: ConLeche.Cached.defeqSpineC_spec  Verify_Cached_DiscC1.lean:359 *)
Theorem CL_Cached_defeqSpineC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_defeqSpineI mode (CL_mkFEnv env) eager f d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_defeqSpine_FueledM (CL_fueledFns mode eager env) env d a b) v))
Proof
  rpt gen_tac >>
  disch_then (assume_tac o SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_def] o
              MATCH_MP CL_Cached_defEqListC_spec) >>
  simp [CL_Cached_triple_iff_run, Once CL_Cached_defeqSpineI_def, CL_defeqSpine_FueledM_def] >>
  rpt (gen_tac ORELSE DISCH_THEN strip_assume_tac) >>
  Cases_on ‘CL_Expr_getAppFn a’ >> gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  Cases_on ‘CL_Expr_getAppFn b’ >> gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  gvs [CL_StateT_bind_pure, CL_Expr_getAppArgsC_spec] >>
  IF_CASES_TAC >> gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq, Once CL_StateT_bind_ok] >>
  rename1 ‘CL_Cached_isEquivListLM us vs s0 = CL_Except_ok (ob,s1)’ >>
  qspecl_then [‘mode’,‘eager’,‘env’,‘us’,‘vs’,‘s0’] mp_tac
    (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_def] CL_Cached_isEquivListLM_spec) >>
  impl_tac >- (simp []) >> disch_then drule >> strip_tac >>
  Cases_on ‘ob’ >> gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  Cases_on ‘x’ >> gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure_eq] >>
  first_x_assum (qspecl_then [‘d’,‘REVERSE (CL_Expr_getAppArgs a)’,
    ‘REVERSE (CL_Expr_getAppArgs b)’,‘s1’] mp_tac) >>
  simp [CL_Cached_AllWS_reverse_eq, CL_Cached_allWS_getAppArgs] >> metis_tac []
QED
