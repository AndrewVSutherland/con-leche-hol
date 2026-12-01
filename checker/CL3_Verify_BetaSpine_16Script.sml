Theory CL3_Verify_BetaSpine_16
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3PairM CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3TeleS CL_T3Triple CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BetaSpine_1
  CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5
  CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9
  CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13
  CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_17
  CL3_Verify_PairM_1 CL3_Verify_Mono_2 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem fueledFns_ok_local[local]:
  (!c d e. CL_FueledM_ok ((CL_fueledFns mode eager env).whnfCore c d e)) /\
  (!d e. CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d e)) /\
  (!d e. CL_FueledM_ok ((CL_fueledFns mode eager env).infer d e)) /\
  (!d a b. CL_FueledM_ok ((CL_fueledFns mode eager env).defeq d a b)) /\
  (!d a b. CL_FueledM_ok ((CL_fueledFns mode eager env).defeqE d a b)) /\
  (!d e. CL_FueledM_ok ((CL_fueledFns mode eager env).inferIO d e))
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- metis_tac [CL_whnfCore_mono]
  >- metis_tac [CL_whnf_mono]
  >- metis_tac [CL_inferTypeCore_mono]
  >- metis_tac [CL_isDefEqCore_mono]
  >- (drule (Q.SPECL [`mode`, `eager`, `env`] CL_pureFns_mono) >>
      simp [CL_FnsRefines_def, CL_FnsRel_PairM_def, CL_PairM_ok_def] >>
      metis_tac [])
  >- metis_tac [CL_inferTypeIO_mono]
QED

(* Lean: ConLeche.whnfAppW_atF  Verify_BetaSpine.lean:402 *)
Theorem CL_whnfAppW_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (FF:num) (xs:CL_Expr list) (v:CL_Expr).
    CL_whnfAppW_FueledM mode (CL_fueledFns mode eager env) env d v xs FF =
      CL_whnfAppW_CheckM mode (CL_pureFns mode eager env FF) env d v xs
Proof
  rpt gen_tac >> qid_spec_tac `v` >>
  Induct_on `xs` >-
    simp [CL_whnfAppW_nil_FueledM, fueledFns_ok_local,
          CL_whnfAppW_nil_CheckM, CL_FueledM_pure_def] >>
  rpt gen_tac >>
  Cases_on `?ty body. v = CL_Expr_lam ty body`
  >- gvs [CL_whnfAppW_lam_FueledM, fueledFns_ok_local,
          CL_whnfAppW_lam_CheckM, CL_betaPeelW_atF] >>
  fs [] >>
  simp [Once CL_whnfAppW_ne_lam_FueledM, fueledFns_ok_local] >>
  simp [Once CL_whnfAppW_ne_lam_CheckM] >>
  simp [CL_FueledM_bind_def, CL_iotaRec_atF] >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >>
  qx_gen_tac `opt` >> Cases_on `opt` >> simp [CL_FueledM_pure_def]
QED
