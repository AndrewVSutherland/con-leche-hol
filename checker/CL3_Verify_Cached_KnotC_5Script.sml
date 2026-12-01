Theory CL3_Verify_Cached_KnotC_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Cached_CoreC CLT_Kernel_Expr CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Kernel_Env
  CLT_Verify_EnvWF CLT_Verify_Shift CLT3_Cached_StateC CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
  CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3 CL3_Verify_Cached_SimC_4
  CL3_Verify_Cached_SimC_5 CL3_Verify_Cached_SimC_6 CL3_Verify_Cached_KnotC_1 CL3_Verify_Cached_KnotC_2
  CL3_Verify_Cached_KnotC_3 CL3_Verify_Cached_KnotC_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.memoEI_infer_spec  Verify_Cached_KnotC.lean:176 *)
Theorem CL_Cached_memoEI_infer_spec:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (f:num).
    CL_EnvWF env ==>
    CL_Cached_BodySpec mode eager env (CL_Cached_inferBodyI mode (CL_mkFEnv env) eager f F)
      (CL_inferBody_FueledM (CL_fueledFns mode eager env) env) ==>
    (!(s0:CL_Cached_CState) (d:num) (i:CL_Expr).
       CL_Cached_CSOK mode eager env s0 ==>
       CL_Expr_WScoped d i ==>
       CL_Triple_CheckCM (CL_Cached_inferI mode (CL_mkFEnv env) eager (f + 1) F d i)
         (\(s:CL_Cached_CState). s = s0)
         (\(r:CL_Expr) (s':CL_Cached_CState).
            CL_Cached_CSOK mode eager env s' /\
            CL_Cached_Runs ((CL_fueledFns mode eager env).infer d i) r /\
            CL_Expr_WScoped d r))
Proof
  simp [CL_Cached_BodySpec_def, CL_Triple_CheckCM_run, GSYM ADD1,
        Once CL_Cached_inferI_def, CL_Cached_memoEI_def,
        CL_StateT_bind_ok, CL_StateT_get_apply] >>
  rpt gen_tac >> rpt disch_tac >> rpt gen_tac >> rpt disch_tac >>
  rpt gen_tac >> Cases_on `FLOOKUP s0.inferC i` >>
  gvs [CL_StateT_bind_ok, CL_StateT_modify_apply, CL_StateT_pure_apply] >>
  metis_tac [CL_Cached_CSOK_infer_hit, CL_Cached_CSOK_infer_hit_ws,
             CL_Cached_Runs_infer_of_body, CL_Cached_CSOK_infer_insert]
QED
