Theory CL3_Verify_Cached_DiscC4_16
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Core CLT3_Kernel_Env CLT_Kernel_Env CLT_Verify_Shift CLT3_Cached_CoreC CLT_Kernel_ExprOps
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4
  CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8
  CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12
  CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16
  CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18 CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20
  CL3_Verify_BetaSpine_21 CL3_Verify_BetaSpine_22 CL3_Verify_BetaSpine_23 CL3_Verify_BetaSpine_24
  CL3_Verify_BetaSpine_25 CL3_Verify_BetaSpine_26 CL3_Verify_BetaSpine_27 CL3_Verify_BetaSpine_28
  CL3_Verify_BetaSpine_29 CL3_Verify_BetaSpine_30 CL3_Verify_BetaSpine_31 CL3_Verify_BetaSpine_32
  CL3_Verify_BetaSpine_33 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_Grind_1
  CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5
  CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_DiscC4_1
  CL3_Verify_Cached_DiscC4_2 CL3_Verify_Cached_DiscC4_3 CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6
  CL3_Verify_Cached_DiscC4_7 CL3_Verify_Cached_DiscC4_9 CL3_Verify_Cached_DiscC4_10 CL3_Verify_Cached_DiscC4_11
  CL3_Verify_Cached_DiscC4_12 CL3_Verify_Cached_DiscC4_13 CL3_Verify_Cached_DiscC4_14
  CL3_Verify_Cached_DiscC4_15
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.PendOK.cont  Verify_Cached_DiscC4.lean:549 *)
Theorem CL_Cached_PendOK_cont:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (pend:CL_Expr list) (e:CL_Expr) (e':CL_Expr).
    CL_Cached_PendOK mode eager env c d pend e ==>
    CL_Cached_Runs (CL_whnfCoreStepW_FueledM mode (CL_fueledFns mode eager env) env c d e)
      (CL_WhnfStep_cont e') ==>
    CL_Cached_PendOK mode eager env c d pend e'
Proof
  rw [CL_Cached_PendOK_def] >>
  metis_tac [CL_Cached_Runs_whnfCore_of_cont]
QED

(* Lean: ConLeche.Cached.PendOK.contCheap  Verify_Cached_DiscC4.lean:561 *)
Theorem CL_Cached_PendOK_contCheap:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (pend:CL_Expr list) (e:CL_Expr) (e':CL_Expr).
    CL_Cached_PendOK mode eager env T d pend e ==>
    CL_Cached_whnfCoreCheapSafeC (CL_Expr_getAppFn e) e ==>
    CL_Cached_Runs (CL_whnfCoreStepW_FueledM mode (CL_fueledFns mode eager env) env c d e)
      (CL_WhnfStep_cont e') ==>
    CL_Cached_PendOK mode eager env T d pend e'
Proof
  metis_tac [CL_Cached_whnfCoreStepW_cheap, CL_Cached_PendOK_cont]
QED

(* Lean: ConLeche.Cached.Runs.whnfCore_of_doneCheap  Verify_Cached_DiscC4.lean:573 *)
Theorem CL_Cached_Runs_whnfCore_of_doneCheap:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (e:CL_Expr) (v:CL_Expr).
    CL_Cached_whnfCoreCheapSafeC (CL_Expr_getAppFn e) e ==>
    CL_Cached_Runs (CL_whnfCoreStepW_FueledM mode (CL_fueledFns mode eager env) env c d e)
      (CL_WhnfStep_done v) ==>
    CL_Cached_Runs ((CL_fueledFns mode eager env).whnfCore T d e) v
Proof
  metis_tac [CL_Cached_whnfCoreStepW_cheap, CL_Cached_Runs_whnfCore_of_done]
QED
