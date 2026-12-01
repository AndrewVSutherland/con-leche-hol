Theory CL3_Verify_Cached_DiscC2_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CoreC CLT3_Cached_StateC CLT3_Kernel_Core
  CLT3_Kernel_Error CLT3_Kernel_FEnv CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Level CLT_Kernel_Name CLT3_Kernel_Env CLT_Verify_EnvWF CLT_Verify_Shift CL_T3InstancesPairM
  CL_T3PairM CL_T3Triple CL_T3FEnvOk CL_T3TeleS CLT3_Kernel_PropRead CLT_Kernel_PropRead CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3
  CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5 CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7
  CL3_Verify_Cached_DiscC1_8 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3
  CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7
  CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_5
  CL3_Verify_Cached_SimC_6 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4
  CL3_Verify_Fueled_5 CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4
  CL3_Verify_Cached_SimCEff_5 CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_8
  CL3_Verify_Cached_SimCEff_9 CL3_Verify_Cached_SimCEff_10 CL3_Verify_Cached_SimCEff_11
  CL3_Verify_Cached_SimCEff_12 CL3_Verify_Cached_SimCEff_13 CL3_Verify_Cached_SimCEff_14
  CL3_Verify_Cached_SimCEff_15 CL3_Verify_Cached_SimCEff_16 CL3_Verify_Cached_SimCEff_17
  CL3_Verify_Cached_SimCEff_18 CL3_Verify_Cached_SimCEff_19 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* A common sufficiently large fuel witnesses all successful subcalls. *)
Definition disc_eventual_def:
  disc_eventual x v <=> ?n:num. !m. n <= m ==> x m = CL_Except_ok v
End

Theorem disc_eventual_from_run:
  CL_FueledM_ok x /\ CL_Cached_Runs x v ==> disc_eventual x v
Proof
  rw [CL_FueledM_ok_def, CL_Cached_Runs_def, disc_eventual_def] >> metis_tac []
QED

Theorem disc_eventual_to_run:
  disc_eventual x v ==> CL_Cached_Runs x v
Proof
  rw [disc_eventual_def, CL_Cached_Runs_def] >> metis_tac [LESS_EQ_REFL]
QED

Theorem disc_eventual_bind:
  disc_eventual x a ==> disc_eventual (k a) b ==> disc_eventual (CL_FueledM_bind x k) b
Proof
  rw [disc_eventual_def, CL_FueledM_bind_def, CL_Except_bind_ok] >>
  qexists_tac ‘n + n'’ >> rpt strip_tac >> qexists_tac ‘a’ >>
  conj_tac >> first_x_assum irule >> decide_tac
QED

Theorem disc_eventual_pure:
  disc_eventual (CL_FueledM_pure a) a
Proof
  simp [disc_eventual_def, CL_FueledM_pure_def]
QED

Theorem disc_fueled_ok[simp]:
  CL_FueledM_ok ((CL_fueledFns mode eager env).inferIO d e) /\
  CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d e) /\
  CL_FueledM_ok ((CL_fueledFns mode eager env).infer d e) /\
  CL_FueledM_ok ((CL_fueledFns mode eager env).defeq d e b) /\
  CL_FueledM_ok (CL_liftFueled_FueledM w (oopt:'a option))
Proof
  simp [CL_FueledM_ok_def, CL_fueledFns_def, CL_liftFueled_atF] >>
  metis_tac [CL_inferTypeIO_mono, CL_whnf_mono, CL_inferTypeCore_mono, CL_isDefEqCore_mono]
QED

Theorem disc_eventual_state:
  P /\ disc_eventual x v ==> P /\ CL_Cached_Runs x v
Proof
  metis_tac [disc_eventual_to_run]
QED

Theorem disc_bind_state:
  CL_Cached_Runs x a ==> CL_FueledM_ok x /\ (P /\ disc_eventual (k a) b) ==>
  P /\ disc_eventual (CL_FueledM_bind x k) b
Proof
  metis_tac [disc_eventual_from_run, disc_eventual_bind]
QED

val disc_spec = REWRITE_RULE [CL_Triple_CheckCM_run];
val disc_inferIO = disc_spec CL_Cached_SSimC_inferIO_spec;
val disc_whnf = disc_spec CL_Cached_SSimC_whnf_spec;
val disc_infer = disc_spec CL_Cached_SSimC_infer_spec;
val disc_defeq = disc_spec CL_Cached_SSimC_defeq_spec;
val disc_equiv = disc_spec CL_Cached_isEquivLM_spec;
val disc_lift = disc_spec CL_Cached_liftFueled_spec;
val disc_inst = disc_spec CL_Cached_inst1M_spec;

val disc_inv = gvs [Once CL_StateT_bind_ok];
fun disc_next spec =
  disc_inv >> drule_all_then strip_assume_tac spec >> gvs [];
fun disc_bind spec =
  disc_next spec >>
  FIRST_ASSUM (fn th =>
    match_mp_tac (MATCH_MP disc_bind_state th) >> simp []);

val disc_pure = gvs [CL_StateT_pure_apply, disc_eventual_pure, CL_Cached_Runs_pure];

val disc_irrel_walk =
  disc_bind disc_inferIO >> disc_bind disc_inferIO >> disc_bind disc_whnf >>
  BasicProvers.TOP_CASE_TAC >> disc_pure >>
  disc_next disc_equiv >> disc_bind disc_lift >>
  disc_bind disc_inferIO >> disc_bind disc_inferIO >> disc_bind disc_whnf >>
  BasicProvers.TOP_CASE_TAC >> disc_pure >>
  disc_next disc_equiv >> disc_bind disc_lift >> disc_pure;

(* Lean: ConLeche.Cached.propIrrelC_spec  Verify_Cached_DiscC2.lean:29 *)
Theorem CL_Cached_propIrrelC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_propIrrelI mode (CL_mkFEnv env) eager f d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_propIrrel_FueledM (CL_fueledFns mode eager env) env d a b) v))
Proof
  simp [CL_Triple_CheckCM_run] >> rpt (gen_tac ORELSE disch_tac) >>
  fs [Once CL_Cached_propIrrelI_def, CL_StateT_bind_pure,
      CL_Cached_mkFEnv_find_fun, CL_Cached_mkFEnv_findTable_fun] >>
  irule disc_eventual_state >> simp [CL_propIrrel_FueledM_def] >>
  IF_CASES_TAC >> disc_pure >>
  IF_CASES_TAC >> disc_pure >>
  disc_irrel_walk
QED

(* Lean: ConLeche.Cached.proofIrrelC_spec  Verify_Cached_DiscC2.lean:43 *)
Theorem CL_Cached_proofIrrelC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_proofIrrelI mode (CL_mkFEnv env) eager f d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_proofIrrel_FueledM (CL_fueledFns mode eager env) d a b) v))
Proof
  simp [CL_Triple_CheckCM_run] >> rpt (gen_tac ORELSE disch_tac) >>
  fs [Once CL_Cached_proofIrrelI_def, CL_StateT_bind_pure] >>
  irule disc_eventual_state >> simp [CL_proofIrrel_FueledM_def] >>
  disc_irrel_walk
QED

(* Lean: ConLeche.Cached.etaCertC_spec  Verify_Cached_DiscC2.lean:62 *)
Theorem CL_Cached_etaCertC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (ty1:CL_Expr) (body1:CL_Expr) (b:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d ty1 ==>
       CL_Expr_WScoped d body1 ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_etaCertI mode (CL_mkFEnv env) eager f d ty1 body1 b)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_etaCert_FueledM mode (CL_fueledFns mode eager env) env d ty1 body1 b) v))
Proof
  simp [CL_Triple_CheckCM_run] >> rpt (gen_tac ORELSE disch_tac) >>
  fs [Once CL_Cached_etaCertI_def, CL_StateT_bind_pure, LET_THM] >>
  irule disc_eventual_state >> simp [CL_etaCert_FueledM_def, LET_THM] >>
  IF_CASES_TAC >> disc_pure >>
  disc_bind disc_inferIO >> disc_bind disc_whnf >>
  BasicProvers.TOP_CASE_TAC >> disc_pure >>
  rename1 ‘CL_Expr_WScoped d (CL_Expr_forallE ty2 cod2)’ >>
  fs [CL_Cached_wscoped_forallE_eq] >>
  disc_bind disc_defeq >> IF_CASES_TAC >> disc_pure >>
  disc_next disc_inst >>
  ‘CL_Expr_WScoped (d + 1) (CL_Expr_instantiate1 body1 (CL_Expr_fvar d ty1) 0)’ by
    metis_tac [CL_Cached_wscoped_open] >>
  ‘CL_Expr_WScoped (d + 1) (CL_Expr_app b (CL_Expr_fvar d ty1))’ by
    (simp [CL_Cached_wscoped_app_eq, CL_Cached_wscoped_fvar_eq] >>
     metis_tac [CL_Cached_wscoped_succ]) >>
  disc_bind disc_defeq >> IF_CASES_TAC >> disc_pure >>
  IF_CASES_TAC >> disc_pure >>
  disc_bind disc_infer >> disc_next disc_inst >>
  ‘CL_Expr_WScoped (d + 1) (CL_Expr_instantiate1 cod2 (CL_Expr_fvar d ty1) 0)’ by
    metis_tac [CL_Cached_wscoped_open] >>
  disc_bind disc_defeq >> IF_CASES_TAC >> disc_pure
QED
