Theory CL3_Verify_BetaSpine_18
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3PairM CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3TeleS CL_T3Triple CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Fueled_1
  CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5 CL3_Verify_BetaSpine_1
  CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3 CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5
  CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7 CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9
  CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11 CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13
  CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15 CL3_Verify_BetaSpine_16 CL3_Verify_BetaSpine_17
  CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem CL_BetaSpine_18_fueled_projections[local]:
  ((CL_fueledFns mode eager env).whnfCore c d e ff =
   (CL_pureFns mode eager env ff).whnfCore c d e) /\
  ((CL_fueledFns mode eager env).whnf d e ff =
   (CL_pureFns mode eager env ff).whnf d e)
Proof
  simp [CL_fueledFns_def, CL_whnfCore_def, CL_whnf_def]
QED

(* Lean: ConLeche.whnfCoreStepW_atF  Verify_BetaSpine.lean:449 *)
Theorem CL_whnfCoreStepW_atF:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (FF:num) (e:CL_Expr).
    CL_whnfCoreStepW_FueledM mode (CL_fueledFns mode eager env) env c d e FF =
      CL_whnfCoreStepW_CheckM mode (CL_pureFns mode eager env FF) env c d e
Proof
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_whnfCoreStepW_FueledM_def, CL_whnfCoreStepW_CheckM_def,
        CL_FueledM_pure_def, CL_FueledM_throw_def, CL_FueledM_bind_def,
        CL_BetaSpine_18_fueled_projections, CL_whnfAppW_atF] >>
  Cases_on `c` >>
  simp [CL_FueledM_bind_def, CL_BetaSpine_18_fueled_projections,
        CL_reduceProjCore_atF] >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> gen_tac >>
  AP_TERM_TAC >> simp [FUN_EQ_THM] >> Cases >> simp [CL_FueledM_pure_def]
QED

(* Closure of FueledM under the control flow used by the iota and app loops. *)
Theorem CL_BetaSpine_18_ok_if[local]:
  CL_FueledM_ok x /\ CL_FueledM_ok y ==>
  CL_FueledM_ok (if b then x else y)
Proof
  Cases_on `b` >> simp []
QED

Theorem CL_BetaSpine_18_fields_ok[local]:
  CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d e) /\
  CL_FueledM_ok ((CL_fueledFns mode eager env).infer d e) /\
  CL_FueledM_ok ((CL_fueledFns mode eager env).defeq d e b) /\
  CL_FueledM_ok ((CL_fueledFns mode eager env).inferIO d e)
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >>
  metis_tac [CL_whnf_mono, CL_inferTypeCore_mono, CL_isDefEqCore_mono,
             CL_inferTypeIO_mono]
QED

fun fueled_case_tac (g as (_, w)) =
  let val (_, t, _) = TypeBase.dest_case (rand w)
  in (Cases_on [ANTIQUOTE t] >> simp []) g end;

fun fueled_ok_tac thms =
  rpt (FIRST [CHANGED_TAC (asm_simp_tac (srw_ss()) thms),
              irule CL_FueledM_ok_bind >> conj_tac,
              irule CL_BetaSpine_18_ok_if >> conj_tac,
              gen_tac, fueled_case_tac]);

val fueled_base = [CL_FueledM_ok_pure, CL_FueledM_ok_throw,
                   CL_BetaSpine_18_fields_ok];

Theorem CL_BetaSpine_18_liftFueled_ok[local]:
   CL_FueledM_ok (CL_liftFueled_FueledM what oo)
Proof
  Cases_on `oo` >>
  simp [Once CL_liftFueled_FueledM_def] >>
  fueled_ok_tac (fueled_base)
QED

Theorem CL_BetaSpine_18_defEqList_ok[local]:
  !xs ys. CL_FueledM_ok (CL_defEqList_FueledM (CL_fueledFns mode eager env) env d xs ys)
Proof
  Induct_on `xs` >> Cases_on `ys` >>
  simp [Once CL_defEqList_FueledM_def] >>
  fueled_ok_tac (fueled_base)
QED

Theorem CL_BetaSpine_18_iotaCertsFull_ok[local]:
  !xs ty. CL_FueledM_ok (CL_iotaCertsFull_FueledM (CL_fueledFns mode eager env) env d ty xs)
Proof
  Induct_on `xs` >> Cases_on `ty` >>
  simp [Once CL_iotaCertsFull_FueledM_def] >>
  fueled_ok_tac (fueled_base)
QED

Theorem CL_BetaSpine_18_formerSortLoop_ok[local]:
  !n d e. CL_FueledM_ok (CL_formerSortLoop_FueledM (CL_fueledFns mode eager env).whnf d n e)
Proof
  Induct_on `n` >> rpt gen_tac >>
  simp [Once CL_formerSortLoop_FueledM_def] >>
  fueled_ok_tac (fueled_base)
QED

Theorem CL_BetaSpine_18_formerNeverZeroAt_ok[local]:
   CL_FueledM_ok (CL_formerNeverZeroAt_FueledM (CL_fueledFns mode eager env).whnf cv caps us)
Proof
  simp [Once CL_formerNeverZeroAt_FueledM_def] >>
  fueled_ok_tac (fueled_base @ [CL_BetaSpine_18_formerSortLoop_ok])
QED

Theorem CL_BetaSpine_18_iotaCase3At_ok[local]:
   CL_FueledM_ok (CL_iotaCase3At_FueledM (CL_fueledFns mode eager env).whnf findQ isK induct us)
Proof
  simp [Once CL_iotaCase3At_FueledM_def] >>
  fueled_ok_tac (fueled_base @ [CL_BetaSpine_18_formerNeverZeroAt_ok])
QED

Theorem CL_BetaSpine_18_iotaCaseAt_ok[local]:
   CL_FueledM_ok (CL_iotaCaseAt_FueledM (CL_fueledFns mode eager env).whnf findQ isK induct us)
Proof
  simp [Once CL_iotaCaseAt_FueledM_def] >>
  fueled_ok_tac (fueled_base @ [CL_BetaSpine_18_iotaCase3At_ok])
QED

Theorem CL_BetaSpine_18_familyNeverZeroAt_ok[local]:
   CL_FueledM_ok (CL_familyNeverZeroAt_FueledM (CL_fueledFns mode eager env).whnf cv caps us)
Proof
  simp [Once CL_familyNeverZeroAt_FueledM_def] >>
  fueled_ok_tac (fueled_base @ [CL_BetaSpine_18_formerNeverZeroAt_ok])
QED

Theorem CL_BetaSpine_18_iotaIndexOk_ok[local]:
   CL_FueledM_ok (CL_iotaIndexOk_FueledM (CL_fueledFns mode eager env) env d mi rp cnp ty margs idx)
Proof
  simp [Once CL_iotaIndexOk_FueledM_def] >>
  fueled_ok_tac (fueled_base @ [CL_BetaSpine_18_defEqList_ok])
QED

Theorem CL_BetaSpine_18_proofIrrel_ok[local]:
   CL_FueledM_ok (CL_proofIrrel_FueledM (CL_fueledFns mode eager env) d a b)
Proof
  simp [Once CL_proofIrrel_FueledM_def] >>
  fueled_ok_tac (fueled_base @ [CL_BetaSpine_18_liftFueled_ok])
QED

Theorem CL_BetaSpine_18_majorToCtor_ok[local]:
   CL_FueledM_ok (CL_majorToCtor_FueledM mode (CL_fueledFns mode eager env) env d recName isK rules major)
Proof
  simp [Once CL_majorToCtor_FueledM_def] >>
  fueled_ok_tac (fueled_base @ [CL_BetaSpine_18_familyNeverZeroAt_ok, CL_BetaSpine_18_proofIrrel_ok])
QED

Theorem CL_BetaSpine_18_litMajorToCtor_ok[local]:
   CL_FueledM_ok (CL_litMajorToCtor_FueledM (CL_fueledFns mode eager env) env d e)
Proof
  Cases_on `e` >> TRY (rename1 `CL_Expr_lit l` >> Cases_on `l`) >>
  simp [Once CL_litMajorToCtor_FueledM_def] >>
  fueled_ok_tac (fueled_base)
QED

Theorem CL_BetaSpine_18_prepareMajor_ok[local]:
   CL_FueledM_ok (CL_prepareMajor_FueledM mode (CL_fueledFns mode eager env) env d recName isK rules major)
Proof
  simp [Once CL_prepareMajor_FueledM_def] >>
  fueled_ok_tac (fueled_base @ [CL_BetaSpine_18_majorToCtor_ok, CL_BetaSpine_18_litMajorToCtor_ok])
QED

Theorem CL_BetaSpine_18_iotaRec_ok[local]:
   CL_FueledM_ok (CL_iotaRec_FueledM mode (CL_fueledFns mode eager env) env d e)
Proof
  simp [Once CL_iotaRec_FueledM_def] >>
  fueled_ok_tac (fueled_base @ [CL_BetaSpine_18_prepareMajor_ok, CL_BetaSpine_18_iotaCaseAt_ok, CL_BetaSpine_18_defEqList_ok, CL_BetaSpine_18_iotaCertsFull_ok, CL_BetaSpine_18_iotaIndexOk_ok, CL_BetaSpine_18_liftFueled_ok])
QED

Theorem CL_BetaSpine_18_betaPeel_ok[local]:
  (!e. CL_FueledM_ok (k e)) ==>
  !xs t acc. CL_FueledM_ok (CL_betaPeel_FueledM mode (CL_fueledFns mode eager env) env d k t acc xs)
Proof
  strip_tac >> Induct_on `xs` >> Cases_on `t` >>
  simp [Once CL_betaPeel_FueledM_def] >>
  fueled_ok_tac (fueled_base)
QED

Theorem CL_BetaSpine_18_whnfApp_ok[local]:
  (!e. CL_FueledM_ok (k e)) ==>
  !xs v. CL_FueledM_ok (CL_whnfApp_FueledM mode (CL_fueledFns mode eager env) env d k v xs)
Proof
  strip_tac >> Induct_on `xs` >> Cases_on `v` >>
  simp [Once CL_whnfApp_FueledM_def] >>
  fueled_ok_tac (fueled_base @ [CL_BetaSpine_18_betaPeel_ok, CL_BetaSpine_18_iotaRec_ok])
QED

(* Lean: ConLeche.whnfApp_mono  Verify_BetaSpine.lean:461 *)
Theorem CL_whnfApp_mono:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (xs:CL_Expr list) (v:CL_Expr) (FF:num) (F':num) (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except).
    (!(a0:CL_Expr). CL_FueledM_ok (k a0)) ==>
    (!(kF:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (kF':CL_Expr -> (CL_CheckError, CL_Expr) CL_Except).
       (!(e:CL_Expr). k e FF = kF e) ==>
       (!(e:CL_Expr). k e F' = kF' e) ==>
       FF <= F' ==>
       (!(res:CL_Expr).
          CL_whnfApp_CheckM mode (CL_pureFns mode eager env FF) env d kF v xs = CL_Except_ok res ==>
          CL_whnfApp_CheckM mode (CL_pureFns mode eager env F') env d kF' v xs = CL_Except_ok res))
Proof
  rpt strip_tac >>
  `CL_FueledM_ok (CL_whnfApp_FueledM mode (CL_fueledFns mode eager env) env d k v xs)` by
    simp [CL_BetaSpine_18_whnfApp_ok] >>
  drule_then (qspecl_then [`FF`, `F'`, `res`] mp_tac)
    (iffLR CL_FueledM_ok_def) >>
  asm_simp_tac (srw_ss()) [CL_whnfApp_atF] >>
  metis_tac [CL_whnfApp_atF]
QED
