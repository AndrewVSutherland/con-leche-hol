Theory CL3_Verify_Cached_DiscC4_20
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Cached_CoreC CLT3_Cached_StateC CLT_Kernel_Expr CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT_Kernel_ExprOps CLT_Kernel_Env CLT_Verify_Shift CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_BetaSpine_1
  CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5
  CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9
  CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13
  CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16 CL3_Verify_BetaSpine_17
  CL3_Verify_BetaSpine_18 CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20 CL3_Verify_BetaSpine_21
  CL3_Verify_BetaSpine_22 CL3_Verify_BetaSpine_23 CL3_Verify_BetaSpine_24 CL3_Verify_BetaSpine_25
  CL3_Verify_BetaSpine_26 CL3_Verify_BetaSpine_27 CL3_Verify_BetaSpine_28 CL3_Verify_BetaSpine_29
  CL3_Verify_BetaSpine_30 CL3_Verify_BetaSpine_31 CL3_Verify_BetaSpine_32 CL3_Verify_BetaSpine_33
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2
  CL3_Verify_Cached_SimCEff_4 CL3_Verify_Cached_SimCEff_5 CL3_Verify_Cached_SimCEff_6
  CL3_Verify_Cached_SimCEff_8 CL3_Verify_Cached_SimCEff_9 CL3_Verify_Cached_SimCEff_10
  CL3_Verify_Cached_SimCEff_11 CL3_Verify_Cached_SimCEff_12 CL3_Verify_Cached_SimCEff_13
  CL3_Verify_Cached_SimCEff_14 CL3_Verify_Cached_SimCEff_15 CL3_Verify_Cached_SimCEff_16
  CL3_Verify_Cached_SimCEff_17 CL3_Verify_Cached_SimCEff_18 CL3_Verify_Cached_SimCEff_19
  CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4
  CL3_Verify_Cached_DiscC1_5 CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7 CL3_Verify_Cached_DiscC1_8
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_DiscC4_1 CL3_Verify_Cached_DiscC4_2
  CL3_Verify_Cached_DiscC4_3 CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6 CL3_Verify_Cached_DiscC4_7
  CL3_Verify_Cached_DiscC4_9 CL3_Verify_Cached_DiscC4_10 CL3_Verify_Cached_DiscC4_11
  CL3_Verify_Cached_DiscC4_12 CL3_Verify_Cached_DiscC4_13 CL3_Verify_Cached_DiscC4_14
  CL3_Verify_Cached_DiscC4_15 CL3_Verify_Cached_DiscC4_16 CL3_Verify_Cached_DiscC4_17
  CL3_Verify_Cached_DiscC4_18 CL3_Verify_Cached_DiscC4_19
  CL3_Verify_Mono_3 CL_Kernel_ExprOps_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: added instances of ConLeche.Cached.CoreFns.ioView_whnf *)
Theorem CL_Cached_CoreFns_ioView_whnf_FueledM:
  !(r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (e:CL_Expr). (CL_CoreFns_ioView_FueledM r).whnf d e = r.whnf d e)
Proof
  simp [CL_CoreFns_ioView_FueledM_def]
QED

Theorem CL_Cached_CoreFns_ioView_whnf_PairM:
  !(r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (e:CL_Expr). (CL_CoreFns_ioView_PairM r).whnf d e = r.whnf d e)
Proof
  simp [CL_CoreFns_ioView_PairM_def]
QED

(* Aux: added instances of ConLeche.Cached.CoreFns.ioView_infer *)
Theorem CL_Cached_CoreFns_ioView_infer_FueledM:
  !(r:CL_CoreFns_FueledM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_FueledM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_FueledM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_FueledM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (e:CL_Expr). (CL_CoreFns_ioView_FueledM r).infer d e = r.inferIO d e)
Proof
  simp [CL_CoreFns_ioView_FueledM_def]
QED

Theorem CL_Cached_CoreFns_ioView_infer_PairM:
  !(r:CL_CoreFns_PairM).
    (!(a0:bool) (a1:num) (a2:CL_Expr). CL_PairM_ok (r.whnfCore a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.whnf a0 a1)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.infer a0 a1)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeq a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr) (a2:CL_Expr). CL_PairM_ok (r.defeqE a0 a1 a2)) /\
    (!(a0:num) (a1:CL_Expr). CL_PairM_ok (r.inferIO a0 a1)) ==>
    (!(d:num) (e:CL_Expr). (CL_CoreFns_ioView_PairM r).infer d e = r.inferIO d e)
Proof
  simp [CL_CoreFns_ioView_PairM_def]
QED

Theorem spine_whnf_ok[local]:
  CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d e)
Proof
  simp [CL_FueledM_ok_def, CL_fueledFns_def] >> metis_tac [CL_whnf_mono]
QED

Theorem spine_io_ok[local]:
  CL_FueledM_ok (CL_inferSpineIO_FueledM (CL_fueledFns mode eager env) d ty acc args)
Proof
  simp [CL_FueledM_ok_def, CL_inferSpineIO_atF] >> metis_tac [CL_inferSpineIO_mono]
QED

(* Successful calls can share the maximum of their fuel witnesses. *)
Theorem spine_runs_bind[local]:
  CL_Cached_Runs m a ==>
  CL_FueledM_ok m /\ CL_FueledM_ok (k a) /\ CL_Cached_Runs (k a) v ==>
  CL_Cached_Runs (CL_FueledM_bind m k) v
Proof
  rw [CL_Cached_Runs_def, CL_FueledM_ok_def, CL_FueledM_bind_def] >>
  qexists_tac ‘MAX FF FF'’ >>
  ‘FF <= MAX FF FF' /\ FF' <= MAX FF FF'’ by simp [arithmeticTheory.MAX_DEF] >>
  res_tac >> simp [CL_Except_bind_simps]
QED

fun spine_bind pat =
  qpat_assum pat (fn th => match_mp_tac (MATCH_MP (GEN_ALL spine_runs_bind) th));

Theorem spine_open_scoped[local]:
  CL_Expr_WScoped d (CL_Expr_instantiateList (CL_Expr_forallE dom body) acc 0) /\
  CL_Expr_WScoped d a ==>
  CL_Expr_WScoped d (CL_Expr_instantiateList dom acc 0) /\
  CL_Expr_WScoped d (CL_Expr_instantiateList body (a::acc) 0)
Proof
  simp [CL_Cached_instList_forallE_eq, CL_Cached_wscoped_forallE_eq,
        CL_Expr_instantiateList_cons] >>
  metis_tac [CL_Cached_wscoped_instantiate1_gen]
QED

Theorem spine_open_single[local]:
  CL_Expr_WScoped d (CL_Expr_forallE dom body) /\ CL_Expr_WScoped d a ==>
  CL_Expr_WScoped d dom /\ CL_Expr_WScoped d (CL_Expr_instantiateList body [a] 0)
Proof
  mp_tac (Q.INST [‘acc’ |-> ‘[]’] spine_open_scoped) >>
  simp [CL_Expr_instantiateList_nil]
QED
val spine_inst_run = SIMP_RULE bool_ss [CL_Triple_CheckCM_run] CL_Cached_instListRevM_spec;
val spine_whnf_run = SIMP_RULE bool_ss [CL_Triple_CheckCM_run] CL_Cached_SSimC_whnf_spec;

Theorem spine_infer_ok[local]:
  CL_FueledM_ok ((CL_fueledFns mode eager env).infer d e)
Proof
  simp [CL_FueledM_ok_def, CL_fueledFns_def] >> metis_tac [CL_inferTypeCore_mono]
QED

Theorem spine_arg_ok[local]:
  CL_FueledM_ok (CL_defeqArg_FueledM (CL_fueledFns mode eager env) d a ta dom)
Proof
  simp [CL_FueledM_ok_def, CL_defeqArg_atF] >> metis_tac [CL_defeqArg_mono]
QED

Theorem spine_c_ok[local]:
  CL_FueledM_ok (CL_inferSpine_FueledM (CL_fueledFns mode eager env) d ty acc args)
Proof
  simp [CL_FueledM_ok_def, CL_inferSpine_atF] >> metis_tac [CL_inferSpine_mono]
QED

Theorem spine_fueled_throw_bind[local]:
  CL_FueledM_bind (CL_FueledM_throw e) k = CL_FueledM_throw e
Proof
  simp [FUN_EQ_THM, CL_FueledM_bind_def, CL_FueledM_throw_def, CL_Except_bind_simps]
QED

Theorem spine_arg_guard_ok[local]:
  CL_FueledM_ok k ==>
  CL_FueledM_ok (CL_FueledM_bind ((CL_fueledFns mode eager env).infer d a)
    (\ta. CL_FueledM_bind (CL_defeqArg_FueledM (CL_fueledFns mode eager env) d a ta dom)
      (\b. if b then k else CL_FueledM_throw err)))
Proof
  rpt strip_tac >> irule CL_FueledM_ok_bind >> simp [spine_infer_ok] >>
  gen_tac >> irule CL_FueledM_ok_bind >> simp [spine_arg_ok] >>
  Cases >> simp [CL_FueledM_ok_throw]
QED

Theorem spine_arg_guard_runs[local]:
  CL_Cached_Runs ((CL_fueledFns mode eager env).infer d a) ta ==>
  CL_Cached_Runs (CL_defeqArg_FueledM (CL_fueledFns mode eager env) d a ta dom) T ==>
  CL_FueledM_ok k /\ CL_Cached_Runs k v ==>
  CL_Cached_Runs (CL_FueledM_bind ((CL_fueledFns mode eager env).infer d a)
    (\ta. CL_FueledM_bind (CL_defeqArg_FueledM (CL_fueledFns mode eager env) d a ta dom)
      (\b. if b then k else CL_FueledM_throw err))) v
Proof
  rpt strip_tac >> spine_bind ‘CL_Cached_Runs ((CL_fueledFns _ _ _).infer _ _) ta’ >>
  simp [spine_infer_ok] >>
  conj_tac
  >- (irule CL_FueledM_ok_bind >> simp [spine_arg_ok] >> Cases >> simp [CL_FueledM_ok_throw]) >>
  spine_bind ‘CL_Cached_Runs (CL_defeqArg_FueledM _ _ _ _ _) T’ >> simp [spine_arg_ok]
QED

Theorem spine_cached_guard_ok[local]:
  CL_StateT_bind m (\ta. CL_StateT_bind (q ta)
     (\r. if r then k else CL_StateT_bind (CL_StateT_throw err) (\xr. k))) s = CL_Except_ok p <=>
  ?ta s1 s2. m s = CL_Except_ok (ta,s1) /\ q ta s1 = CL_Except_ok (T,s2) /\ k s2 = CL_Except_ok p
Proof
  simp [CL_StateT_bind_ok, CL_StateT_bind_throw, COND_RAND, COND_RATOR, CL_StateT_throw_apply] >>
  metis_tac []
QED

val spine_infer_run = SIMP_RULE bool_ss [CL_Triple_CheckCM_run] CL_Cached_SSimC_infer_spec;
val spine_arg_run = SIMP_RULE bool_ss [CL_Triple_CheckCM_run] CL_Cached_defeqArgC_spec;

val enter = rpt (gen_tac ORELSE disch_then strip_assume_tac);
val unpack1 = qpat_x_assum ‘CL_StateT_bind _ _ _ = CL_Except_ok _’ (strip_assume_tac o SIMP_RULE (srw_ss()) [Once CL_StateT_bind_ok]);
(* Specialise to the recursive call before simplifying its reversed stack. *)
fun spine_apply_ih pat = qpat_assum pat (fn eq =>
  case List.rev (snd (strip_comb (lhs (concl eq)))) of
    st :: _ :: acc :: ty :: _ =>
      first_assum (drule_all_then strip_assume_tac o
        SIMP_RULE (srw_ss()) [REVERSE_SNOC] o SPECL [ty, acc, st])
  | _ => NO_TAC);

val guard_steps =
  qpat_x_assum ‘CL_StateT_bind _ _ _ = CL_Except_ok _’
    (strip_assume_tac o SIMP_RULE (srw_ss()) [spine_cached_guard_ok]) >>
  drule_all spine_infer_run >> strip_tac >>
  drule_all spine_arg_run >> strip_tac;
val guard_runs =
  qpat_assum ‘CL_Cached_Runs ((CL_fueledFns _ _ _).infer _ _) _’ (fn th =>
    qpat_assum ‘CL_Cached_Runs (CL_defeqArg_FueledM _ _ _ _ _) T’ (fn th2 =>
      match_mp_tac (MATCH_MP (MATCH_MP (GEN_ALL spine_arg_guard_runs) th) th2)));

(* Lean: ConLeche.Cached.inferSpineC_spec  Verify_Cached_DiscC4.lean:794 *)
Theorem CL_Cached_inferSpineC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (args:CL_Expr list) (ty:CL_Expr) (acc:CL_Expr list) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d (CL_Expr_instantiateList ty (REVERSE acc) 0) ==>
       CL_Cached_AllWS d args ==>
       CL_Triple_CheckCM (CL_Cached_inferSpineI mode (CL_mkFEnv env) eager f F d ty acc args)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_inferSpine_FueledM (CL_fueledFns mode eager env) d ty (REVERSE acc) args) v /\
            CL_Expr_WScoped d v))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> simp_tac bool_ss [CL_Triple_CheckCM_run] >> Induct
  >- (simp [Once CL_Cached_inferSpineI_def, Once CL_inferSpine_FueledM_def] >> enter >>
      drule_all spine_inst_run >> simp [CL_Cached_Runs_pure]) >>
  rpt gen_tac >> rename1 ‘a::args’ >> Cases_on ‘ty’ >>
  simp [CL_Cached_AllWS_cons_eq] >> enter >>
  qpat_x_assum ‘CL_Cached_inferSpineI _ _ _ _ _ _ _ _ _ _ = _’
    (assume_tac o SIMP_RULE (srw_ss()) [] o ONCE_REWRITE_RULE [CL_Cached_inferSpineI_def]) >>
  ONCE_REWRITE_TAC [CL_inferSpine_FueledM_def] >> simp [REVERSE_SNOC, spine_fueled_throw_bind] >>
  TRY (qpat_assum ‘CL_Expr_WScoped _ (CL_Expr_instantiateList (CL_Expr_forallE _ _) _ 0)’
      (K ALL_TAC) >>
      rename1 ‘CL_Expr_instantiateList (CL_Expr_forallE dom body) (REVERSE acc) 0’ >>
      ‘CL_Expr_WScoped d (CL_Expr_instantiateList dom (REVERSE acc) 0) /\
       CL_Expr_WScoped d (CL_Expr_instantiateList body (a::REVERSE acc) 0)’
         by metis_tac [spine_open_scoped] >>
      unpack1 >> drule_all spine_inst_run >> strip_tac >> gvs [] >>
      guard_steps >>
      (spine_apply_ih ‘CL_Cached_inferSpineI _ _ _ _ _ _ _ _ _ _ = _’ >> simp []) >>
      (guard_runs >> simp [spine_c_ok]) >> NO_TAC) >>
  (unpack1 >> drule_all spine_inst_run >> strip_tac >> gvs []) >>
  (unpack1 >> drule_all spine_whnf_run >> strip_tac) >>
  rename1 ‘CL_Cached_Runs ((CL_fueledFns _ _ _).whnf _ _) w’ >>
  Cases_on ‘w’ >> fs [CL_StateT_throw_apply] >>
  rename1 ‘CL_Expr_WScoped d (CL_Expr_forallE dom body)’ >>
  ‘CL_Expr_WScoped d dom /\ CL_Expr_WScoped d (CL_Expr_instantiateList body [a] 0)’
    by metis_tac [spine_open_single] >>
  guard_steps >>
  (spine_apply_ih ‘CL_Cached_inferSpineI _ _ _ _ _ _ _ _ _ _ = _’ >> simp []) >>
  (
    spine_bind ‘CL_Cached_Runs ((CL_fueledFns _ _ _).whnf _ _) (CL_Expr_forallE _ _)’ >>
    simp [spine_whnf_ok, spine_arg_guard_ok, spine_c_ok] >>
    guard_runs >> simp [spine_c_ok])
QED

(* Lean: ConLeche.Cached.inferSpineIOC_spec  Verify_Cached_DiscC4.lean:815 *)
Theorem CL_Cached_inferSpineIOC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (args:CL_Expr list) (ty:CL_Expr) (acc:CL_Expr list) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d (CL_Expr_instantiateList ty (REVERSE acc) 0) ==>
       CL_Cached_AllWS d args ==>
       CL_Triple_CheckCM (CL_Cached_inferSpineIOI mode (CL_mkFEnv env) eager f d ty acc args)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_inferSpineIO_FueledM (CL_fueledFns mode eager env) d ty (REVERSE acc) args) v /\
            CL_Expr_WScoped d v))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> simp_tac bool_ss [CL_Triple_CheckCM_run] >> Induct
  >- (simp [CL_Triple_CheckCM_run, Once CL_Cached_inferSpineIOI_def,
            Once CL_inferSpineIO_FueledM_def] >> enter >>
      (drule_all spine_inst_run >> simp [CL_Cached_Runs_pure])) >>
  rpt gen_tac >> rename1 ‘a::args’ >> Cases_on ‘ty’ >>
  simp [CL_Cached_AllWS_cons_eq] >> enter >>
  qpat_x_assum ‘CL_Cached_inferSpineIOI _ _ _ _ _ _ _ _ _ = _’
    (assume_tac o SIMP_RULE (srw_ss()) [REVERSE_SNOC] o ONCE_REWRITE_RULE [CL_Cached_inferSpineIOI_def]) >>
  ONCE_REWRITE_TAC [CL_inferSpineIO_FueledM_def] >> simp [REVERSE_SNOC] >>
  (TRY (qpat_assum ‘CL_Expr_WScoped _ (CL_Expr_instantiateList (CL_Expr_forallE _ _) _ 0)’ (K ALL_TAC) >>
      rename1 ‘CL_Expr_instantiateList (CL_Expr_forallE dom body) (REVERSE acc) 0’ >>
      ‘CL_Expr_WScoped d (CL_Expr_instantiateList body (a::REVERSE acc) 0)’
        by metis_tac [spine_open_scoped] >>
      (spine_apply_ih ‘CL_Cached_inferSpineIOI _ _ _ _ _ _ _ _ _ = _’ >> simp []) >> NO_TAC)) >>
  (unpack1 >> drule_all spine_inst_run >> strip_tac >> gvs []) >>
  (unpack1 >> drule_all spine_whnf_run >> strip_tac) >>
  rename1 ‘CL_Cached_Runs ((CL_fueledFns _ _ _).whnf _ _) w’ >>
  Cases_on ‘w’ >> fs [CL_StateT_throw_apply] >>
  gvs [CL_Triple_CheckCM_run] >>
  rename1 ‘CL_Expr_WScoped d (CL_Expr_forallE dom body)’ >>
  ‘CL_Expr_WScoped d (CL_Expr_instantiateList body [a] 0)’ by metis_tac [spine_open_single] >>
  (spine_apply_ih ‘CL_Cached_inferSpineIOI _ _ _ _ _ _ _ _ _ = _’ >> simp []) >>
  (spine_bind ‘CL_Cached_Runs ((CL_fueledFns _ _ _).whnf _ _) (CL_Expr_forallE _ _)’ >>
  simp [spine_whnf_ok, spine_io_ok])
QED
