Theory CL3_Verify_Cached_DiscC5_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_CoreC CLT3_Kernel_Error CLT3_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_FEnv CLT_Kernel_Env
  CLT_Verify_Shift CLT3_Cached_StateC CLT_Kernel_ExprOps CL_Kernel_Expr_2 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_DiscC1_1
  CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4 CL3_Verify_Cached_DiscC1_5
  CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7 CL3_Verify_Cached_DiscC1_8 CL3_Kernel_Core_1
  CL3_Verify_Mono_3 CL3_Kernel_Core_2 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3
  CL3_Verify_Cached_SimC_4 CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_SimCEff_1
  CL3_Verify_Cached_SimCEff_2 CL3_Verify_Cached_SimCEff_4 CL3_Verify_Cached_SimCEff_5
  CL3_Verify_Cached_SimCEff_6 CL3_Verify_Cached_SimCEff_8 CL3_Verify_Cached_SimCEff_9
  CL3_Verify_Cached_SimCEff_10 CL3_Verify_Cached_SimCEff_11 CL3_Verify_Cached_SimCEff_12
  CL3_Verify_Cached_SimCEff_13 CL3_Verify_Cached_SimCEff_14 CL3_Verify_Cached_SimCEff_15
  CL3_Verify_Cached_SimCEff_16 CL3_Verify_Cached_SimCEff_17 CL3_Verify_Cached_SimCEff_18
  CL3_Verify_Cached_SimCEff_19 CL3_Verify_Cached_DiscC5_1 CL3_Verify_Cached_DiscC5_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem disc5_fueled_ok[local]:
  (!mode eager env d e.
    CL_FueledM_ok ((CL_fueledFns mode eager env).infer d e)) /\
  (!mode eager env d a b.
    CL_FueledM_ok ((CL_fueledFns mode eager env).defeq d a b))
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >>
  metis_tac [CL_inferTypeCore_mono, CL_isDefEqCore_mono]
QED

Theorem disc5_runs_bind[local]:
  CL_Cached_Runs m a /\ CL_FueledM_ok m /\ CL_FueledM_ok (k a) /\
  CL_Cached_Runs (k a) b ==> CL_Cached_Runs (CL_FueledM_bind m k) b
Proof
  rw [CL_Cached_Runs_def, CL_FueledM_bind_def, CL_Except_bind_ok,
      CL_FueledM_ok_def] >>
  rename1 `m fm = CL_Except_ok a` >> rename1 `k a fk = CL_Except_ok b` >>
  qexistsl_tac [`MAX fm fk`, `a`] >>
  metis_tac [MAX_LE, LESS_EQ_REFL]
QED

Theorem disc5_ok_bind[local]:
  CL_FueledM_ok m ==> (!a. CL_FueledM_ok (k a)) ==>
  CL_FueledM_ok (CL_FueledM_bind m k)
Proof
  metis_tac [CL_FueledM_ok_bind]
QED

(* Lean: ConLeche.Cached.defeqBindersInnerC_spec  Verify_Cached_DiscC5.lean:162 *)
Theorem CL_Cached_defeqBindersInnerC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(lam:bool) (d:num) (b1:CL_Expr) (b2:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped (d + 1) b1 ==>
       CL_Expr_WScoped (d + 1) b2 ==>
       CL_Triple_CheckCM (CL_Cached_defeqBindersInnerI mode (CL_mkFEnv env) eager f lam d b1 b2)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_defeqBindersInner_FueledM mode (CL_fueledFns mode eager env) lam d b1 b2) v))
Proof
  rpt gen_tac >> DISCH_TAC >>
  drule_then (assume_tac o SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run])
    CL_Cached_SSimC_defeq_spec >>
  drule_then (assume_tac o SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run])
    CL_Cached_SSimC_infer_spec >>
  gvs [CL_Triple_CheckCM_run, Once CL_Cached_defeqBindersInnerI_def,
       CL_defeqBindersInner_FueledM_def] >> rpt strip_tac >>
  gvs [Once CL_StateT_bind_ok] >>
  rename1 `CL_Cached_defeqI mode _ eager f (d + 1) b1 b2 s0 = CL_Except_ok (r, s1)` >>
  `CL_Cached_CSOK mode eager env s1 /\
   CL_Cached_Runs ((CL_fueledFns mode eager env).defeq (d + 1) b1 b2) r`
    by metis_tac [] >>
  Cases_on `r` >> Cases_on `lam /\ CL_CheckMode_verifiedChecks mode` >>
  gvs [CL_StateT_pure_apply] >>
  TRY (irule disc5_runs_bind >>
       (conj_tac >- simp [disc5_fueled_ok]) >> qexists_tac `F` >>
       simp [disc5_fueled_ok, CL_FueledM_ok_pure, CL_Cached_Runs_pure] >> NO_TAC) >>
  TRY (irule disc5_runs_bind >>
       (conj_tac >- simp [disc5_fueled_ok]) >> qexists_tac `T` >>
       simp [disc5_fueled_ok, CL_FueledM_ok_pure, CL_Cached_Runs_pure] >> NO_TAC) >>
  gvs [CL_StateT_bind_ok, CL_StateT_pure_apply] >>
  rename1 `CL_Cached_inferI mode _ eager f F (d + 1) b1 s1 = CL_Except_ok (t1, s2)` >>
  rename1 `CL_Cached_inferI mode _ eager f F (d + 1) b2 s2 = CL_Except_ok (t2, s3)` >>
  `CL_Cached_CSOK mode eager env s2 /\
   CL_Cached_Runs ((CL_fueledFns mode eager env).infer (d + 1) b1) t1 /\
   CL_Expr_WScoped (d + 1) t1` by metis_tac [] >>
  `CL_Cached_CSOK mode eager env s3 /\
   CL_Cached_Runs ((CL_fueledFns mode eager env).infer (d + 1) b2) t2 /\
   CL_Expr_WScoped (d + 1) t2` by metis_tac [] >>
  rename1 `CL_Cached_defeqI mode _ eager f (d + 1) t1 t2 s3 = CL_Except_ok (r', s4)` >>
  `CL_Cached_CSOK mode eager env s4 /\
   CL_Cached_Runs ((CL_fueledFns mode eager env).defeq (d + 1) t1 t2) r'`
    by metis_tac [] >>
  Cases_on `r'` >> gvs [CL_StateT_pure_apply] >>
  irule disc5_runs_bind >>
  (conj_tac >- simp [disc5_fueled_ok]) >> qexists_tac `T` >>
  simp [disc5_fueled_ok, disc5_ok_bind, CL_FueledM_ok_pure, COND_RAND] >>
  irule disc5_runs_bind >>
  (conj_tac >- simp [disc5_fueled_ok]) >> qexists_tac `t1` >>
  simp [disc5_fueled_ok, disc5_ok_bind, CL_FueledM_ok_pure, COND_RAND] >>
  irule disc5_runs_bind >>
  (conj_tac >- simp [disc5_fueled_ok]) >> qexists_tac `t2` >>
  simp [disc5_fueled_ok, disc5_ok_bind, CL_FueledM_ok_pure, COND_RAND] >>
  irule disc5_runs_bind >>
  (conj_tac >- simp [disc5_fueled_ok]) >>
  FIRST [qexists_tac `T` >> simp [CL_FueledM_ok_pure, CL_Cached_Runs_pure] >> NO_TAC,
         qexists_tac `F` >> simp [CL_FueledM_ok_pure, CL_Cached_Runs_pure]]
QED

(* Lean: ConLeche.Cached.defeqDomainC_spec  Verify_Cached_DiscC5.lean:174 *)
Theorem CL_Cached_defeqDomainC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (fvs:CL_Expr list) (ty1:CL_Expr) (ty2:CL_Expr) (dom2:CL_Expr) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d (CL_Expr_instantiateList ty1 (REVERSE fvs) 0) ==>
       CL_Expr_WScoped d dom2 ==>
       CL_Triple_CheckCM (CL_Cached_defeqDomainI mode (CL_mkFEnv env) eager f d fvs ty1 ty2 dom2)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs
              (CL_defeqDomain_FueledM (CL_fueledFns mode eager env) d (REVERSE fvs) ty1 ty2 dom2)
              v))
Proof
  rpt gen_tac >> DISCH_TAC >>
  drule_then (assume_tac o SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run])
    CL_Cached_SSimC_defeq_spec >>
  rpt strip_tac >>
  gvs [CL_Triple_CheckCM_run, Once CL_Cached_defeqDomainI_def,
       CL_defeqDomain_FueledM_def] >>
  Cases_on `ty1 = ty2` >>
  gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure, Once CL_StateT_bind_ok] >>
  imp_res_tac (SIMP_RULE (srw_ss()) [CL_Triple_CheckCM_run]
    CL_Cached_instListRevM_spec) >> gvs [] >>
  metis_tac []
QED
