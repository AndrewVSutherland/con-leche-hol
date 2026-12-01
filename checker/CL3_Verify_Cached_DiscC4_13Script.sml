Theory CL3_Verify_Cached_DiscC4_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT3_Cached_CoreC CLT_Kernel_Env
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Cached_DiscC4_1 CL3_Verify_Cached_DiscC4_2
  CL3_Verify_Cached_DiscC4_3 CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6 CL3_Verify_Cached_DiscC4_7
  CL3_Verify_Cached_DiscC4_9 CL3_Verify_Cached_DiscC4_10 CL3_Verify_Cached_DiscC4_11
  CL3_Verify_Cached_DiscC4_12
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.whnfCore_cheapHead  Verify_Cached_DiscC4.lean:505 *)
Theorem CL_Cached_whnfCore_cheapHead:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (h:CL_Expr).
    (case h of CL_Expr_lam _ _ => T | (h1:CL_Expr) => CL_Cached_isStuckHeadC h1) ==>
    (CL_fueledFns mode eager env).whnfCore T d h = (CL_fueledFns mode eager env).whnfCore c d h
Proof
  rw [FUN_EQ_THM, CL_fueledFns_def, CL3_Kernel_TypeChecker_1Theory.CL_whnfCore_def,
      CL_pureFns_def] >>
  Cases_on ‘x’ >>
  simp [CL_coreKnot_CheckM_def] >>
  Cases_on ‘h’ >> gvs [CL_Cached_isStuckHeadC_def, CL_whnfCoreBody_CheckM_def]
QED
