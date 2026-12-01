Theory CL3_Verify_Cached_DiscC4_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT3_Cached_CoreC CLT_Kernel_Env
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_DiscC4_1 CL3_Verify_Cached_DiscC4_2
  CL3_Verify_Cached_DiscC4_3 CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6 CL3_Verify_Cached_DiscC4_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.Runs.whnfCore_stuckHead  Verify_Cached_DiscC4.lean:389 *)
Theorem CL_Cached_Runs_whnfCore_stuckHead:
  !(eager:bool) (env:CL_Env) (c:bool) (d:num) (h:CL_Expr).
    CL_Cached_isStuckHeadC h ==>
    CL_Cached_Runs ((CL_fueledFns CL_CheckMode_verified eager env).whnfCore c d h) h
Proof
  let
    val coreKnot_one = SIMP_RULE (srw_ss()) []
      (Q.SPECL [‘mode’, ‘eager’, ‘env’, ‘wrap’, ‘0’]
         (CONJUNCT2 CL_coreKnot_CheckM_def))
  in
    rpt gen_tac >> Cases_on ‘h’ >>
    simp [CL_Cached_isStuckHeadC_def, CL_Cached_Runs_def] >>
    qexists_tac ‘1’ >>
    simp [CL_fueledFns_def, CL_whnfCore_def, CL_pureFns_def,
          coreKnot_one, CL_whnfCoreBody_CheckM_def]
  end
QED
