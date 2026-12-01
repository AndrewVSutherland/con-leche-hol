Theory CL3_Verify_Cached_DiscC4_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Cached_CoreC CLT_Kernel_ExprOps CLT_Kernel_Env
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4
  CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8
  CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12
  CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16
  CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18 CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20
  CL3_Verify_BetaSpine_21 CL3_Verify_BetaSpine_22 CL3_Verify_BetaSpine_23 CL3_Verify_BetaSpine_24
  CL3_Verify_BetaSpine_25 CL3_Verify_BetaSpine_26 CL3_Verify_BetaSpine_27 CL3_Verify_BetaSpine_28
  CL3_Verify_BetaSpine_29 CL3_Verify_BetaSpine_30 CL3_Verify_BetaSpine_31 CL3_Verify_BetaSpine_32
  CL3_Verify_BetaSpine_33 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_DiscC4_1
  CL3_Verify_Cached_DiscC4_2 CL3_Verify_Cached_DiscC4_3 CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6
  CL3_Verify_Cached_DiscC4_7 CL3_Verify_Cached_DiscC4_9 CL3_Verify_Cached_DiscC4_10 CL3_Verify_Cached_DiscC4_11
  CL3_Verify_Cached_DiscC4_12 CL3_Verify_Cached_DiscC4_13
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.whnfCoreStepW_cheap  Verify_Cached_DiscC4.lean:514 *)
Theorem CL_Cached_whnfCoreStepW_cheap:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (e:CL_Expr).
    CL_Cached_whnfCoreCheapSafeC (CL_Expr_getAppFn e) e ==>
    CL_whnfCoreStepW_FueledM mode (CL_fueledFns mode eager env) env T d e =
      CL_whnfCoreStepW_FueledM mode (CL_fueledFns mode eager env) env c d e
Proof
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_Cached_whnfCoreCheapSafeC_def, CL_whnfCoreStepW_FueledM_def] >>
  strip_tac >> AP_THM_TAC >> AP_TERM_TAC >>
  irule CL_Cached_whnfCore_cheapHead >> first_assum ACCEPT_TAC
QED
