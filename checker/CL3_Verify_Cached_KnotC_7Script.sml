Theory CL3_Verify_Cached_KnotC_7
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
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.memoEI_inferIO_spec  Verify_Cached_KnotC.lean:235 *)
Theorem CL_Cached_memoEI_inferIO_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_EnvWF env ==>
    CL_Cached_BodySpec mode eager env (CL_Cached_inferBodyIOI mode (CL_mkFEnv env) eager f)
      (CL_inferBodyIO_FueledM (CL_CoreFns_ioView_FueledM (CL_fueledFns mode eager env)) env) ==>
    (!(s0:CL_Cached_CState) (d:num) (i:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM (CL_Cached_inferI mode (CL_mkFEnv env) eager (f + 1) T d i)
         (\(s:CL_Cached_CState). s = s0)
         (\(r:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs ((CL_fueledFns mode eager env).inferIO d i) r /\
            CL_Expr_WScoped d r))
Proof
  simp [CL_Cached_BodySpec_def, CL_Triple_CheckCM_def, GSYM ADD1] >>
  rpt strip_tac >>
  qpat_x_assum `CL_Cached_inferI _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp [Once CL_Cached_inferI_def, CL_Cached_memoEI_def,
        CL_StateT_bind_ok, CL_StateT_get_apply] >>
  Cases_on `FLOOKUP s0.inferIOC i` >>
  simp [CL_StateT_bind_ok, CL_StateT_pure_apply, CL_StateT_modify_apply] >>
  disch_then strip_assume_tac >> gvs [] >>
  TRY (qpat_x_assum `FLOOKUP _ _ = NONE` kall_tac >>
       qpat_x_assum `!s0 d i. _` (qspecl_then [`s0`, `d`, `i`] mp_tac) >>
       impl_tac >- first_assum ACCEPT_TAC >>
       impl_tac >- first_assum ACCEPT_TAC >>
       disch_then (qspecl_then [`r`, `s1`] mp_tac) >>
       impl_tac >- first_assum ACCEPT_TAC >> strip_tac) >>
  metis_tac [CL_Cached_CSOK_inferIO_insert, CL_Cached_Runs_inferIO_of_body,
             CL_Cached_CSOK_inferIO_hit, CL_Cached_CSOK_inferIO_hit_ws]
QED
