Theory CL3_Verify_Cached_DiscC1_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_CoreC CLT3_Kernel_Error CLT3_Kernel_CoreDefs CLT_Kernel_Expr CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT_Kernel_Env CLT_Verify_Shift CLT3_Cached_StateC CL3_Verify_Fueled_1 CL3_Verify_Fueled_2
  CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2
  CL3_Verify_Cached_DiscC1_3 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.defeqArgC_spec  Verify_Cached_DiscC1.lean:202 *)
Theorem CL_Cached_defeqArgC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(s0:CL_Cached_CState) (d:num) (a:CL_Expr) (ta:CL_Expr) (ty:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d ta ==>
       CL_Expr_WScoped d ty ==>
       CL_Triple_CheckCM (CL_Cached_defeqArgI mode (CL_mkFEnv env) eager f d a ta ty)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_defeqArg_FueledM (CL_fueledFns mode eager env) d a ta ty) v))
Proof
  rpt strip_tac >>
  Cases_on `CL_Expr_isEagerReduce a` >>
  simp [CL_Cached_defeqArgI_def, CL_defeqArg_FueledM_def] >-
    metis_tac [CL_Cached_SSimC_defeqE_spec] >>
  metis_tac [CL_Cached_SSimC_defeq_spec]
QED

Theorem fueled_defeq_ok[local]:
  !mode eager env d a b.
    CL_FueledM_ok ((CL_fueledFns mode eager env).defeq d a b)
Proof
  rw [CL_FueledM_ok_def, CL_fueledFns_def] >>
  metis_tac [CL_isDefEqCore_mono]
QED

Theorem fueled_defeq_list_ok[local]:
  !args brgs mode eager env d.
    CL_FueledM_ok (CL_defEqList_FueledM (CL_fueledFns mode eager env) env d args brgs)
Proof
  Induct_on `args` >> Cases_on `brgs` >>
  simp [CL_defEqList_FueledM_def, CL_FueledM_ok_pure] >>
  rpt gen_tac >> irule CL_FueledM_ok_bind >>
  simp [fueled_defeq_ok] >> Cases >> simp [CL_FueledM_ok_pure]
QED

Theorem runs_defeq_list_cons[local]:
  !mode eager env d a b args brgs r v.
    CL_Cached_Runs ((CL_fueledFns mode eager env).defeq d a b) r ==>
    CL_Cached_Runs
      (if r then CL_defEqList_FueledM (CL_fueledFns mode eager env) env d args brgs
       else CL_FueledM_pure F) v ==>
    CL_Cached_Runs (CL_defEqList_FueledM (CL_fueledFns mode eager env) env d
                      (a::args) (b::brgs)) v
Proof
  simp [CL_defEqList_FueledM_def] >> rpt strip_tac >>
  qspec_then `((CL_fueledFns mode eager env).defeq d a b)` mp_tac
    (INST_TYPE [{redex = ``:'beta``, residue = ``:bool``}] CL_Cached_Runs_bind) >>
  simp [fueled_defeq_ok] >>
  disch_then (qspec_then
    `\x:bool. if x then CL_defEqList_FueledM (CL_fueledFns mode eager env) env d args brgs
              else CL_FueledM_pure F` mp_tac) >>
  impl_tac >- (Cases >> simp [fueled_defeq_list_ok, CL_FueledM_ok_pure]) >>
  disch_then (qspecl_then [`r`, `v`] mp_tac) >> simp []
QED

(* Lean: ConLeche.Cached.defEqListC_spec  Verify_Cached_DiscC1.lean:212 *)
Theorem CL_Cached_defEqListC_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_Cached_SSimC mode eager env f ==>
    (!(d:num) (args:CL_Expr list) (brgs:CL_Expr list) (s0:CL_Cached_CState).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Cached_AllWS d args ==>
       CL_Cached_AllWS d brgs ==>
       CL_Triple_CheckCM (CL_Cached_defEqListI mode (CL_mkFEnv env) eager f d args brgs)
         (\(s:CL_Cached_CState). s = s0)
         (\(v:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs (CL_defEqList_FueledM (CL_fueledFns mode eager env) env d args brgs) v))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  drule CL_Cached_SSimC_defeq_spec >>
  simp [CL_Triple_CheckCM_run] >> strip_tac >>
  Induct_on `args` >> Cases_on `brgs` >>
  ONCE_REWRITE_TAC [CL_Cached_defEqListI_def] >>
  simp [CL_StateT_pure_apply, CL_Cached_Runs_pure, CL_Cached_AllWS_cons_eq,
        CL_StateT_bind_ok] >>
  TRY (simp [CL_defEqList_FueledM_def, CL_Cached_Runs_pure] >> NO_TAC) >>
  rpt (GEN_TAC ORELSE DISCH_THEN strip_assume_tac) >>
  rename1 `CL_Cached_defeqI _ _ _ _ _ a b s0 = CL_Except_ok (r,s1)` >>
  `CL_Cached_CSOK mode eager env s1 /\
   CL_Cached_Runs ((CL_fueledFns mode eager env).defeq d a b) r` by metis_tac [] >>
  conj_tac >- (Cases_on `r` >> gvs [CL_StateT_pure_apply] >> metis_tac []) >>
  drule_then (irule o SPEC_ALL) runs_defeq_list_cons >>
  Cases_on `r` >> gvs [CL_StateT_pure_apply, CL_Cached_Runs_pure] >> metis_tac []
QED
