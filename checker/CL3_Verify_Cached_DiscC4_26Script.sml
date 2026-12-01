Theory CL3_Verify_Cached_DiscC4_26
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_ExprOps CL_Verify_Abstract_1 CLT_Verify_Shift CLT3_Kernel_Error CLT3_Kernel_Env CLT_Kernel_Env
  CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4
  CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8
  CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12
  CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16
  CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18 CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20
  CL3_Verify_BetaSpine_21 CL3_Verify_BetaSpine_22 CL3_Verify_BetaSpine_23 CL3_Verify_BetaSpine_24
  CL3_Verify_BetaSpine_25 CL3_Verify_BetaSpine_26 CL3_Verify_BetaSpine_27 CL3_Verify_BetaSpine_28
  CL3_Verify_BetaSpine_29 CL3_Verify_BetaSpine_30 CL3_Verify_BetaSpine_31 CL3_Verify_BetaSpine_32
  CL3_Verify_BetaSpine_33 CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3
  CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7
  CL3_Verify_Cached_Grind_8 CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4
  CL3_Verify_Fueled_5 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Cached_DiscC4_1 CL3_Verify_Cached_DiscC4_2
  CL3_Verify_Cached_DiscC4_3 CL3_Verify_Cached_DiscC4_5 CL3_Verify_Cached_DiscC4_6 CL3_Verify_Cached_DiscC4_7
  CL3_Verify_Cached_DiscC4_9 CL3_Verify_Cached_DiscC4_10 CL3_Verify_Cached_DiscC4_11
  CL3_Verify_Cached_DiscC4_12 CL3_Verify_Cached_DiscC4_13 CL3_Verify_Cached_DiscC4_14
  CL3_Verify_Cached_DiscC4_15 CL3_Verify_Cached_DiscC4_16 CL3_Verify_Cached_DiscC4_17
  CL3_Verify_Cached_DiscC4_18 CL3_Verify_Cached_DiscC4_19 CL3_Verify_Cached_DiscC4_20
  CL3_Verify_Cached_DiscC4_21 CL3_Verify_Cached_DiscC4_22 CL3_Verify_Cached_DiscC4_23
  CL3_Verify_Cached_DiscC4_24 CL3_Verify_Cached_DiscC4_25 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.wscoped_abstract1  Verify_Cached_DiscC4.lean:1260 *)
Theorem CL_Cached_wscoped_abstract1:
  !(d:num) (e:CL_Expr) (k:num). CL_Expr_WScoped (d + 1) e ==> CL_Expr_WScoped d (CL_Expr_abstract1 e d k)
Proof
  ACCEPT_TAC CL_WScoped_abstract1
QED

Theorem discC4_inferIO_fueled_ok[local]:
  !mode eager env d e. CL_FueledM_ok ((CL_fueledFns mode eager env).inferIO d e)
Proof
  simp [CL_FueledM_ok_def, CL_fueledFns_def] >> metis_tac [CL_inferTypeIO_mono]
QED

Theorem discC4_inferSpineIO_fueled_ok[local]:
  !mode eager env d ty acc xs.
    CL_FueledM_ok (CL_inferSpineIO_FueledM (CL_fueledFns mode eager env) d ty acc xs)
Proof
  simp [CL_FueledM_ok_def, CL_inferSpineIO_atF] >> metis_tac [CL_inferSpineIO_mono]
QED

(* Lean: ConLeche.Cached.Runs.inferBodyIO_app  Verify_Cached_DiscC4.lean:1266 *)
Theorem CL_Cached_Runs_inferBodyIO_app:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (g:CL_Expr) (a:CL_Expr) (tf:CL_Expr) (v:CL_Expr).
    CL_Cached_Runs ((CL_fueledFns mode eager env).inferIO d (CL_Expr_getAppFn (CL_Expr_app g a))) tf ==>
    CL_Cached_Runs
      (CL_inferSpineIO_FueledM (CL_fueledFns mode eager env) d tf [] (CL_Expr_getAppArgs (CL_Expr_app g a)))
      v ==>
    CL_Cached_Runs
      (CL_inferBodyIO_FueledM (CL_CoreFns_ioView_FueledM (CL_fueledFns mode eager env)) env d
         (CL_Expr_app g a))
      v
Proof
  rpt strip_tac >>
  `CL_Cached_Runs
     (CL_FueledM_bind
       ((CL_fueledFns mode eager env).inferIO d (CL_Expr_getAppFn (CL_Expr_app g a)))
       (\t. CL_inferSpineIO_FueledM (CL_fueledFns mode eager env) d t []
               (CL_Expr_getAppArgs (CL_Expr_app g a)))) v`
    by (irule CL_Cached_Runs_bind >> simp [discC4_inferIO_fueled_ok,
          discC4_inferSpineIO_fueled_ok] >> metis_tac []) >>
  fs [CL_Cached_Runs_def] >> metis_tac [CL_inferSpineIO_sound_body]
QED
