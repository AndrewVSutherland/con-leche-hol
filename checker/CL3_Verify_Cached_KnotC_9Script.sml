Theory CL3_Verify_Cached_KnotC_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CoreC CLT3_Cached_StateC CLT3_Kernel_Env
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Kernel_FEnv CL_T3Triple CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CLT3_Kernel_Error CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3 CL3_Verify_Cached_DiscC1_4
  CL3_Verify_Cached_DiscC1_5 CL3_Verify_Cached_DiscC1_6 CL3_Verify_Cached_DiscC1_7 CL3_Verify_Cached_DiscC1_8
  CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
  CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3
  CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Cached_KnotC_1 CL3_Verify_Cached_KnotC_2
  CL3_Verify_Cached_KnotC_3 CL3_Verify_Cached_KnotC_4 CL3_Verify_Cached_KnotC_5 CL3_Verify_Cached_KnotC_6
  CL3_Verify_Cached_KnotC_7 CL3_Verify_Cached_KnotC_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.memoBI_defeq_spec  Verify_Cached_KnotC.lean:286 *)
Theorem CL_Cached_memoBI_defeq_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_EnvWF env ==>
    CL_Cached_BodySpecB mode eager env (CL_Cached_defeqBodyI mode (CL_mkFEnv env) eager f)
      (CL_defeqBody_FueledM mode eager (CL_fueledFns mode eager env) env) ==>
    (!(s0:CL_Cached_CState) (d:num) (a:CL_Expr) (b:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d b ==>
       CL_Triple_CheckCM (CL_Cached_defeqI mode (CL_mkFEnv env) eager (f + 1) d a b)
         (\(s:CL_Cached_CState). s = s0)
         (\(r:bool) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\ CL_Cached_Runs ((CL_fueledFns mode eager env).defeq d a b) r))
Proof
  simp [CL_Cached_BodySpecB_def, CL_Triple_CheckCM_run, GSYM ADD1,
        Once CL_Cached_defeqI_def, CL_Cached_memoBI_def,
        Once CL_StateT_bind_ok, CL_StateT_get_apply] >>
  rpt (gen_tac ORELSE disch_tac) >>
  Cases_on ‘FLOOKUP s0.defeqC (a,b)’ >>
  gvs [CL_StateT_bind_ok, CL_StateT_modify_apply, CL_StateT_pure_apply] >-
   (qpat_x_assum ‘!s d a b. _’ (qspecl_then [‘s0’, ‘d’, ‘a’, ‘b’] mp_tac) >>
    simp [] >> strip_tac >> conj_tac >-
    (irule CL_Cached_CSOK_defeq_insert >> simp [] >> qexists_tac ‘d’ >> simp []) >>
    irule CL_Cached_Runs_defeq_of_body >> first_assum ACCEPT_TAC) >>
  simp [] >> irule CL_Cached_CSOK_defeq_hit >> simp [] >>
  qpat_x_assum ‘!s d a b. _’ (K ALL_TAC) >> metis_tac []
QED
