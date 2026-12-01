Theory CL3_Verify_Cached_DiscC1_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_CoreDefs CLT_Kernel_Basis_Names CLT3_Cached_CoreC CLT3_Cached_StateC
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Kernel_Env CLT_Verify_Shift
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_Cached_GuardsC_1 CL3_Verify_Cached_GuardsC_2 CL3_Verify_Cached_GuardsC_3
  CL3_Verify_Cached_GuardsC_4 CL3_Verify_Cached_GuardsC_5 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_EnvBound_1
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2
  CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5 CL3_Verify_Cached_DiscC1_6
  CL3_Verify_Cached_DiscC1_7 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: added instances of ConLeche.Cached.reduceNat_nested *)
Theorem CL_Cached_reduceNat_nested_FueledM:
  !(r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (d:num) (e:CL_Expr).
       CL_reduceNat_FueledM r env d e =
         (case e of
            CL_Expr_app f1 b =>
                (case f1 of
                   CL_Expr_const c us =>
                       (case us of
                          [] => CL_reduceNat_FueledM r env d (CL_Expr_app (CL_Expr_const c []) b)
                        | _ :: _ => CL_FueledM_pure NONE)
                 | CL_Expr_app f2 a =>
                       (case f2 of
                          CL_Expr_const c us =>
                              (case us of
                                 [] =>
                                     CL_reduceNat_FueledM r env d
                                       (CL_Expr_app (CL_Expr_app (CL_Expr_const c []) a) b)
                               | _ :: _ => CL_FueledM_pure NONE)
                        | _ => CL_FueledM_pure NONE)
                 | _ => CL_FueledM_pure NONE)
          | _ => CL_FueledM_pure NONE))
Proof
  rpt strip_tac >> Cases_on `e` >> simp [CL_reduceNat_FueledM_def] >>
  rename1 `CL_reduceNat_FueledM r env d (CL_Expr_app x y)` >>
  Cases_on `x` >> simp [CL_reduceNat_FueledM_def] >>
  TRY (rename1 `CL_Expr_const c us` >> Cases_on `us` >> simp [CL_reduceNat_FueledM_def]) >>
  rename1 `CL_reduceNat_FueledM r env d (CL_Expr_app (CL_Expr_app z a) y)` >>
  Cases_on `z` >> simp [CL_reduceNat_FueledM_def] >>
  rename1 `CL_Expr_const c us` >> Cases_on `us` >> simp [CL_reduceNat_FueledM_def]
QED

Theorem CL_Cached_reduceNat_nested_PairM:
  !(r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(env:CL_Env) (d:num) (e:CL_Expr).
       CL_reduceNat_PairM r env d e =
         (case e of
            CL_Expr_app f1 b =>
                (case f1 of
                   CL_Expr_const c us =>
                       (case us of
                          [] => CL_reduceNat_PairM r env d (CL_Expr_app (CL_Expr_const c []) b)
                        | _ :: _ => CL_PairM_pure NONE)
                 | CL_Expr_app f2 a =>
                       (case f2 of
                          CL_Expr_const c us =>
                              (case us of
                                 [] =>
                                     CL_reduceNat_PairM r env d
                                       (CL_Expr_app (CL_Expr_app (CL_Expr_const c []) a) b)
                               | _ :: _ => CL_PairM_pure NONE)
                        | _ => CL_PairM_pure NONE)
                 | _ => CL_PairM_pure NONE)
          | _ => CL_PairM_pure NONE))
Proof
  rpt strip_tac >> Cases_on `e` >> simp [CL_reduceNat_PairM_def] >>
  rename1 `CL_reduceNat_PairM r env d (CL_Expr_app x y)` >>
  Cases_on `x` >> simp [CL_reduceNat_PairM_def] >>
  TRY (rename1 `CL_Expr_const c us` >> Cases_on `us` >> simp [CL_reduceNat_PairM_def]) >>
  rename1 `CL_reduceNat_PairM r env d (CL_Expr_app (CL_Expr_app z a) y)` >>
  Cases_on `z` >> simp [CL_reduceNat_PairM_def] >>
  rename1 `CL_Expr_const c us` >> Cases_on `us` >> simp [CL_reduceNat_PairM_def]
QED

Theorem natc_whnf_ok[local]:
  CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d e)
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >> metis_tac [CL_whnf_mono]
QED

Theorem natc_whnf_run[local]:
  CL_Cached_whnfI mode (CL_mkFEnv env) eager f d e s = CL_Except_ok (w,s') ==>
  CL_Cached_SSimC mode eager env f /\ CL_Cached_CSOK mode eager env s /\
  CL_Expr_WScoped d e ==>
  CL_Cached_CSOK mode eager env s' /\
  CL_Cached_Runs ((CL_fueledFns mode eager env).whnf d e) w
Proof
  mp_tac (Q.SPECL [`mode`,`eager`,`env`,`f`] CL_Cached_SSimC_whnf_spec) >>
  simp [CL_Triple_CheckCM_run] >> metis_tac []
QED

Theorem natc_common_fuel[local]:
  CL_Cached_Runs ((CL_fueledFns mode eager env).whnf d a) w1 ==>
  CL_Cached_Runs ((CL_fueledFns mode eager env).whnf d b) w2 ==>
  ?FF. (CL_fueledFns mode eager env).whnf d a FF = CL_Except_ok w1 /\
       (CL_fueledFns mode eager env).whnf d b FF = CL_Except_ok w2
Proof
  simp [CL_Cached_Runs_def] >> rpt strip_tac >>
  qpat_x_assum `(CL_fueledFns _ _ _).whnf _ a _ = _`
    (fn th1 => qpat_x_assum `(CL_fueledFns _ _ _).whnf _ b _ = _`
      (fn th2 =>
        let val f1 = rand (lhs (concl th1))
            val f2 = rand (lhs (concl th2))
        in assume_tac th1 >> assume_tac th2 >> qexists_tac `^f1 + ^f2` end)) >>
  metis_tac [REWRITE_RULE [CL_FueledM_ok_def] natc_whnf_ok, LESS_EQ_ADD, ADD_COMM]
QED

Theorem natc_binop_scoped[local]:
  CL_Expr_WScoped d (CL_Cached_NatBinOp_result opp a b)
Proof
  Cases_on `opp` >> simp [CL_Cached_NatBinOp_result_def, CL_Expr_WScoped_def]
QED

val natc_pures = [CL_StateT_pure_apply, CL_Cached_Runs_pure, CL_Cached_OptWS_def,
  CL_Expr_WScoped_def, natc_binop_scoped];
val natc_reduce_simp = [CL_reduceNat_FueledM_def, CL_Triple_CheckCM_run,
  CL_StateT_bind_pure, CL_mkFEnv_natLit, CL_Cached_rawNatLitCQ_spec] @ natc_pures;
val natc_eval = [CL_StateT_bind_ok, CL_Cached_maxNatSizeM_def, CL_StateT_get_apply,
  CL_StateT_bind_throw, CL_StateT_throw_apply, CL_StateT_if_apply] @ natc_pures;
fun natc_step arg =
  Q.PAT_ASSUM `CL_Cached_whnfI _ _ _ _ _ ^arg _ = CL_Except_ok (_,_)`
    (fn th => assume_tac th >>
      drule_all_then (CONJUNCTS_THEN ASSUME_TAC) (MATCH_MP natc_whnf_run th));
val natc_at_fuel = [CL_FueledM_bind_def, CL_FueledM_pure_def, CL_Except_bind_simps];
val natc_one_fuel =
  qpat_x_assum `CL_Cached_Runs _ _` mp_tac >>
  simp [CL_Cached_Runs_def] >> disch_then (qx_choose_then `FF` assume_tac) >>
  qexists_tac `FF` >> fs natc_at_fuel;
fun natc_two_fuel arg1 arg2 =
  Q.PAT_ASSUM `CL_Cached_Runs ((CL_fueledFns _ _ _).whnf _ ^arg1) _` (fn th1 =>
    Q.PAT_ASSUM `CL_Cached_Runs ((CL_fueledFns _ _ _).whnf _ ^arg2) _` (fn th2 =>
      mp_tac (MATCH_MP (MATCH_MP natc_common_fuel th1) th2))) >>
  simp [CL_Cached_Runs_def] >> disch_then (qx_choose_then `FF` strip_assume_tac) >>
  qexists_tac `FF` >> fs natc_at_fuel;

(* Lean: ConLeche.Cached.reduceNatC_spec  Verify_Cached_DiscC1.lean:523 *)
Theorem CL_Cached_reduceNatC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (i:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM (CL_Cached_reduceNatI mode (CL_mkFEnv env) eager f d i)
         (\(s:CL_Cached_CState). s = s0)
         (\(oo:CL_Expr option) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_reduceNat_FueledM (CL_fueledFns mode eager env) env d i) oo /\
            CL_Cached_OptWS d oo))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  Cases_on `i` >> simp (Once CL_Cached_reduceNatI_def :: natc_reduce_simp) >>
  rename1 `CL_reduceNat_FueledM _ _ _ (CL_Expr_app x y)` >>
  Cases_on `x` >> simp natc_reduce_simp
  >- (rename1 `CL_Expr_const c us` >> Cases_on `us` >> simp natc_reduce_simp >>
      IF_CASES_TAC >> simp natc_eval >> rpt (FIRST [gen_tac, disch_then strip_assume_tac]) >>
      natc_step ``y:CL_Expr`` >>
      qmatch_asmsub_rename_tac `CL_Cached_whnfI _ _ _ _ _ _ _ = CL_Except_ok (w,_)` >>
      Cases_on `CL_rawNatLitQ w` >> gvs (AllCaseEqs() :: natc_eval) >> natc_one_fuel)
  >> rename1 `CL_reduceNat_FueledM _ _ _ (CL_Expr_app (CL_Expr_app z a) y)` >>
  Cases_on `z` >> simp natc_reduce_simp >>
  rename1 `CL_Expr_const c us` >> Cases_on `us` >> simp natc_reduce_simp >>
  Cases_on `CL_Cached_NatBinOp_ofNameQ c`
  >- (drule_then ASSUME_TAC CL_Cached_NatBinOp_ofNameQ_none >> fs natc_pures)
  >> drule_then (fn th => simp (CONJUNCTS th @ natc_eval)) CL_Cached_NatBinOp_ofNameQ_some >>
  rpt (FIRST [gen_tac, disch_then strip_assume_tac]) >> natc_step ``a:CL_Expr`` >>
  qmatch_asmsub_rename_tac `CL_Cached_whnfI _ _ _ _ _ a _ = CL_Except_ok (w,_)` >>
  Cases_on `CL_rawNatLitQ w` >> gvs natc_eval
  >- natc_one_fuel >>
  natc_step ``y:CL_Expr`` >>
  qmatch_asmsub_rename_tac `CL_Cached_whnfI _ _ _ _ _ y _ = CL_Except_ok (w2,_)` >>
  Cases_on `CL_rawNatLitQ w2` >> gvs natc_eval >>
  TRY (qmatch_asmsub_rename_tac `CL_Cached_natOpRefusal (st:CL_Cached_CState).maxNatSize opp n1 n2` >>
       Cases_on `CL_Cached_natOpRefusal st.maxNatSize opp n1 n2` >>
       gvs (AllCaseEqs() :: natc_eval)) >>
  natc_two_fuel ``a:CL_Expr`` ``y:CL_Expr``
QED
