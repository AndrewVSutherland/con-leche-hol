Theory CL3_Verify_BetaSpine_22
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3PairM CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3TeleS CL_T3Triple CL_Verify_InferLemmas_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_Mono_1 CL3_Verify_Mono_2 CL3_Verify_Mono_3
  CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4
  CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8
  CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12
  CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16
  CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18 CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20
  CL3_Verify_BetaSpine_21
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem appStep_whnfCore_mono[local]:
  !mode eager env c d w a f g res.
    f <= g /\
    CL_appStep_CheckM mode (CL_pureFns mode eager env f) env d
      (\x. CL_whnfCore mode eager env f d x c) w a = CL_Except_ok res ==>
    CL_appStep_CheckM mode (CL_pureFns mode eager env g) env d
      (\x. CL_whnfCore mode eager env g d x c) w a = CL_Except_ok res
Proof
  rpt strip_tac >>
  qspecl_then [`mode`, `eager`, `env`, `d`, `w`, `a`, `f`, `g`,
    `\x n. CL_whnfCore mode eager env n d x c`] mp_tac CL_appStep_mono >>
  simp [CL_FueledM_ok_def] >>
  impl_tac >- metis_tac [CL_whnfCore_mono] >>
  disch_then (qspecl_then [`\x. CL_whnfCore mode eager env f d x c`,
    `\x. CL_whnfCore mode eager env g d x c`] mp_tac) >> simp []
QED

(* Lean: ConLeche.whnfApp_sound_rev  Verify_BetaSpine.lean:740 *)
Theorem CL_whnfApp_sound_rev:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (rxs:CL_Expr list) (h:CL_Expr) (vh:CL_Expr) (vres:CL_Expr) (F0:num) (FF:num).
    CL_whnfCore mode eager env F0 d h c = CL_Except_ok vh ==>
    CL_whnfApp_CheckM mode (CL_pureFns mode eager env FF) env d
      (\(x:CL_Expr). CL_whnfCore mode eager env FF d x c)
      vh
      (REVERSE rxs) =
      CL_Except_ok vres ==>
    (?(F':num). CL_whnfCore mode eager env F' d (CL_Expr_mkAppN h (REVERSE rxs)) c = CL_Except_ok vres)
Proof
  ntac 5 gen_tac >> Induct_on `rxs`
  >- (simp [CL_whnfApp_nil_CheckM, CL_Expr_mkAppN_def] >> metis_tac []) >>
  simp [CL_Expr_mkAppN_append_one] >> rpt strip_tac >>
  drule CL_whnfApp_snoc >> strip_tac >>
  qpat_x_assum `!h vh vres F0 FF. _`
    (qspecl_then [`h'`, `vh`, `w`, `F0`, `F'`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
  qexists_tac `MAX F'' F' + 1` >>
  simp [CL_whnfCore_succ, CL_whnfCoreBody_app_CheckM, CL_whnfCore_def] >>
  `CL_whnfCore mode eager env (MAX F'' F') d (CL_Expr_mkAppN h' (REVERSE rxs)) c = CL_Except_ok w`
    by metis_tac [CL_whnfCore_mono, MAX_LE, LESS_EQ_REFL] >>
  `((CL_pureFns mode eager env (MAX F'' F')).whnfCore c d) =
     (\x. CL_whnfCore mode eager env (MAX F'' F') d x c)`
    by simp [FUN_EQ_THM, CL_whnfCore_def] >>
  simp [CL_ok_bind] >>
  irule appStep_whnfCore_mono >> qexists_tac `F'` >> simp [MAX_LE]
QED

(* Lean: ConLeche.whnfApp_sound  Verify_BetaSpine.lean:765 *)
Theorem CL_whnfApp_sound:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (xs:CL_Expr list) (h:CL_Expr) (vh:CL_Expr) (vres:CL_Expr) (F0:num) (FF:num).
    CL_whnfCore mode eager env F0 d h c = CL_Except_ok vh ==>
    CL_whnfApp_CheckM mode (CL_pureFns mode eager env FF) env d
      (\(x:CL_Expr). CL_whnfCore mode eager env FF d x c)
      vh
      xs =
      CL_Except_ok vres ==>
    (?(F':num). CL_whnfCore mode eager env F' d (CL_Expr_mkAppN h xs) c = CL_Except_ok vres)
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`mode`, `eager`, `env`, `c`, `d`, `REVERSE xs`,
    `h`, `vh`, `vres`, `F0`, `FF`] CL_whnfApp_sound_rev) >> simp []
QED
