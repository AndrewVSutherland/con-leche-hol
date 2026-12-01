Theory CL3_Verify_BetaSpine_28
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Core CLT3_Kernel_Env CLT_Kernel_ExprOps
  CLT_Kernel_Env CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_Knot_1
  CL3_Verify_Knot_2 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4
  CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8
  CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12
  CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16
  CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18 CL3_Verify_BetaSpine_19 CL3_Verify_BetaSpine_20
  CL3_Verify_BetaSpine_21 CL3_Verify_BetaSpine_22 CL3_Verify_BetaSpine_23 CL3_Verify_BetaSpine_24
  CL3_Verify_BetaSpine_25 CL3_Verify_BetaSpine_26 CL3_Verify_BetaSpine_27
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem betaSpine28_bind_assoc:
  CL_Except_bind (CL_Except_bind m f) g =
  CL_Except_bind m (\x. CL_Except_bind (f x) g)
Proof
  Cases_on `m` >> simp [CL_Except_bind_simps]
QED

(* Lean: ConLeche.whnfCoreStepM_run  Verify_BetaSpine.lean:1019 *)
Theorem CL_whnfCoreStepM_run:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (FF:num) (kF:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (e:CL_Expr).
    CL_whnfCoreStepM_CheckM mode (CL_pureFns mode eager env FF) env c d kF e =
      CL_Except_bind (CL_whnfCoreStepW_CheckM mode (CL_pureFns mode eager env FF) env c d e)
        (CL_WhnfStep_run_CheckM kF)
Proof
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_whnfCoreStepM_CheckM_def, CL_whnfCoreStepW_CheckM_def,
        CL_Except_bind_simps, CL_WhnfStep_run_CheckM_def,
        betaSpine28_bind_assoc, GSYM CL_whnfApp_run] >>
  Cases_on `c` >>
  simp [betaSpine28_bind_assoc] >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> gen_tac >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> gen_tac >>
  CASE_TAC >> simp [CL_Except_bind_simps, CL_WhnfStep_run_CheckM_def]
QED

(* A continuation can use a fixed fuel G: ignoring its fuel input makes
   it monotone, and G itself witnesses its soundness. *)
Theorem betaSpine28_stepW_fixed_cont:
  !mode eager env c d FF G e v.
    CL_Except_bind
      (CL_whnfCoreStepW_FueledM mode (CL_fueledFns mode eager env) env c d e FF)
      (CL_WhnfStep_run_CheckM (\x. CL_whnfCore mode eager env G d x c)) =
      CL_Except_ok v ==>
    ?M. CL_whnfCore mode eager env M d e c = CL_Except_ok v
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`mode`, `eager`, `env`, `c`, `d`,
               `\x (n:num). CL_whnfCore mode eager env G d x c`]
             mp_tac CL_whnfCoreStepM_sound >>
  impl_tac >- simp [CL_FueledM_ok_def] >>
  impl_tac >-
   (rw [CL_KSound_def] >> qexists_tac `G` >> simp []) >>
  disch_then (qspecl_then [`e`, `v`, `FF`] mp_tac) >>
  impl_tac >- fs [CL_whnfCoreStepM_run, CL_whnfCoreStepW_atF] >>
  disch_then (qx_choose_then `H` assume_tac) >>
  qexists_tac `H + 1` >> simp [CL_whnfCore_succ]
QED

(* Lean: ConLeche.whnfCore_of_stepW_cont  Verify_BetaSpine.lean:1050 *)
Theorem CL_whnfCore_of_stepW_cont:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (FF:num) (G:num) (e:CL_Expr) (e':CL_Expr) (v:CL_Expr).
    CL_whnfCoreStepW_FueledM mode (CL_fueledFns mode eager env) env c d e FF =
      CL_Except_ok (CL_WhnfStep_cont e') ==>
    (CL_fueledFns mode eager env).whnfCore c d e' G = CL_Except_ok v ==>
    (?(M:num). CL_whnfCore mode eager env M d e c = CL_Except_ok v)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  irule betaSpine28_stepW_fixed_cont >>
  qexistsl_tac [`FF`, `G`] >>
  fs [CL_fueledFns_def, CL_Except_bind_simps, CL_WhnfStep_run_CheckM_def]
QED

(* Lean: ConLeche.whnfCore_of_stepW_done  Verify_BetaSpine.lean:1072 *)
Theorem CL_whnfCore_of_stepW_done:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (FF:num) (e:CL_Expr) (v:CL_Expr).
    CL_whnfCoreStepW_FueledM mode (CL_fueledFns mode eager env) env c d e FF =
      CL_Except_ok (CL_WhnfStep_done v) ==>
    (?(M:num). CL_whnfCore mode eager env M d e c = CL_Except_ok v)
Proof
  rpt gen_tac >> strip_tac >>
  irule betaSpine28_stepW_fixed_cont >>
  qexistsl_tac [`FF`, `FF`] >>
  simp [CL_Except_bind_simps, CL_WhnfStep_run_CheckM_def]
QED
