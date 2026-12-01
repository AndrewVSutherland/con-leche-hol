Theory CL3_Verify_BetaSpine_19
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT3_Kernel_Error
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3PairM CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3TeleS CL_T3Triple CL_Kernel_ExprOps_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1
  CL3_Verify_Fueled_1 CL3_Verify_Fueled_2 CL3_Verify_Fueled_3 CL3_Verify_Fueled_4 CL3_Verify_Fueled_5
  CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_BetaSpine_1 CL3_Verify_BetaSpine_2 CL3_Verify_BetaSpine_3
  CL3_Verify_BetaSpine_4 CL3_Verify_BetaSpine_5 CL3_Verify_BetaSpine_6 CL3_Verify_BetaSpine_7
  CL3_Verify_BetaSpine_8 CL3_Verify_BetaSpine_9 CL3_Verify_BetaSpine_10 CL3_Verify_BetaSpine_11
  CL3_Verify_BetaSpine_12 CL3_Verify_BetaSpine_13 CL3_Verify_BetaSpine_14 CL3_Verify_BetaSpine_15
  CL3_Verify_BetaSpine_16 CL3_Verify_BetaSpine_17 CL3_Verify_BetaSpine_18 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.betaPeel_mono  Verify_BetaSpine.lean:473 *)
Theorem CL_betaPeel_mono:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (xs:CL_Expr list) (acc:CL_Expr list) (t:CL_Expr) (FF:num) (F':num) (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except).
    (!(a0:CL_Expr). CL_FueledM_ok (k a0)) ==>
    (!(kF:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (kF':CL_Expr -> (CL_CheckError, CL_Expr) CL_Except).
       (!(e:CL_Expr). k e FF = kF e) ==>
       (!(e:CL_Expr). k e F' = kF' e) ==>
       FF <= F' ==>
       (!(res:CL_Expr).
          CL_betaPeel_CheckM mode (CL_pureFns mode eager env FF) env d kF t acc xs = CL_Except_ok res ==>
          CL_betaPeel_CheckM mode (CL_pureFns mode eager env F') env d kF' t acc xs = CL_Except_ok res))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  ‘kF = (\x. k x FF) /\ kF' = (\x. k x F')’ by simp [FUN_EQ_THM] >> gvs [] >>
  qid_spec_tac ‘t’ >> qid_spec_tac ‘acc’ >> Induct_on ‘xs’ >>
  simp [CL_betaPeel_CheckM_def] >- metis_tac [CL_FueledM_ok_def] >>
  rpt gen_tac >> Cases_on ‘t’ >> simp [] >>
  metis_tac [CL_FueledM_ok_def]
QED

(* Monadic closure replaces the FueledM subtype's proof field. *)
val bs_leaves = [CL_FueledM_ok_pure, CL_FueledM_ok_throw];
fun bs_split (goal as (_, w)) =
  if boolSyntax.is_cond (rand w) then (IF_CASES_TAC >> simp []) goal
  else if TypeBase.is_case (rand w) then (BasicProvers.TOP_CASE_TAC >> simp []) goal
  else NO_TAC goal;
fun bs_close lemmas =
  rpt gen_tac >> rpt (FIRST (map MATCH_ACCEPT_TAC (bs_leaves @ lemmas) @
    [first_assum MATCH_ACCEPT_TAC,
     irule CL_FueledM_ok_bind >> conj_tac >> rpt gen_tac >> simp [],
     CHANGED_TAC bs_split]));

Theorem bs_whnf[local]:
  !mode eager env d e. CL_FueledM_ok ((CL_fueledFns mode eager env).whnf d e)
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >> metis_tac [CL_whnf_mono]
QED

Theorem bs_infer[local]:
  !mode eager env d e. CL_FueledM_ok ((CL_fueledFns mode eager env).infer d e)
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >> metis_tac [CL_inferTypeCore_mono]
QED

Theorem bs_inferIO[local]:
  !mode eager env d e. CL_FueledM_ok ((CL_fueledFns mode eager env).inferIO d e)
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >> metis_tac [CL_inferTypeIO_mono]
QED

Theorem bs_defeq[local]:
  !mode eager env d a b. CL_FueledM_ok ((CL_fueledFns mode eager env).defeq d a b)
Proof
  simp [CL_fueledFns_def, CL_FueledM_ok_def] >> metis_tac [CL_isDefEqCore_mono]
QED

Theorem bs_lift[local]:
  !what x. CL_FueledM_ok (CL_liftFueled_FueledM what x)
Proof
  rpt gen_tac >> Cases_on ‘x’ >> simp [CL_liftFueled_FueledM_def, CL_FueledM_ok_pure, CL_FueledM_ok_throw]
QED

Theorem bs_formerSortLoop[local]:
  !fuel mode eager env d e.
    CL_FueledM_ok (CL_formerSortLoop_FueledM (CL_fueledFns mode eager env).whnf d fuel e)
Proof
  Induct_on ‘fuel’ >> rpt gen_tac >> simp [Once CL_formerSortLoop_FueledM_def] >>
  bs_close [bs_whnf]
QED

Theorem bs_formerNeverZeroAt[local]:
  !mode eager env cv caps us.
    CL_FueledM_ok (CL_formerNeverZeroAt_FueledM (CL_fueledFns mode eager env).whnf cv caps us)
Proof
  simp [Once CL_formerNeverZeroAt_FueledM_def] >>
  bs_close [bs_formerSortLoop]
QED

Theorem bs_familyNeverZeroAt[local]:
  !mode eager env cv caps us.
    CL_FueledM_ok (CL_familyNeverZeroAt_FueledM (CL_fueledFns mode eager env).whnf cv caps us)
Proof
  simp [Once CL_familyNeverZeroAt_FueledM_def] >>
  bs_close [bs_formerNeverZeroAt]
QED

Theorem bs_iotaCase3At[local]:
  !mode eager env findQ isK induct us.
    CL_FueledM_ok (CL_iotaCase3At_FueledM (CL_fueledFns mode eager env).whnf findQ isK induct us)
Proof
  simp [Once CL_iotaCase3At_FueledM_def] >>
  bs_close [bs_formerNeverZeroAt]
QED

Theorem bs_iotaCaseAt[local]:
  !mode eager env findQ isK induct us.
    CL_FueledM_ok (CL_iotaCaseAt_FueledM (CL_fueledFns mode eager env).whnf findQ isK induct us)
Proof
  simp [Once CL_iotaCaseAt_FueledM_def] >>
  bs_close [bs_iotaCase3At]
QED

Theorem bs_defEqList[local]:
  !xs mode eager env ee d ys.
    CL_FueledM_ok (CL_defEqList_FueledM (CL_fueledFns mode eager env) ee d xs ys)
Proof
  Induct_on ‘xs’ >> rpt gen_tac >> Cases_on ‘ys’ >> simp [Once CL_defEqList_FueledM_def] >>
  bs_close [bs_defeq]
QED

Theorem bs_iotaCertsFull[local]:
  !xs mode eager env ee d ty.
    CL_FueledM_ok (CL_iotaCertsFull_FueledM (CL_fueledFns mode eager env) ee d ty xs)
Proof
  Induct_on ‘xs’ >> rpt gen_tac >> Cases_on ‘ty’ >> simp [Once CL_iotaCertsFull_FueledM_def] >>
  bs_close [bs_infer, bs_defeq]
QED

Theorem bs_iotaIndexOk[local]:
  !mode eager env ee d mI rP cnP ty margs idx.
    CL_FueledM_ok (CL_iotaIndexOk_FueledM (CL_fueledFns mode eager env) ee d mI rP cnP ty margs idx)
Proof
  simp [Once CL_iotaIndexOk_FueledM_def] >>
  bs_close [bs_defEqList]
QED

Theorem bs_proofIrrel[local]:
  !mode eager env d a b.
    CL_FueledM_ok (CL_proofIrrel_FueledM (CL_fueledFns mode eager env) d a b)
Proof
  simp [Once CL_proofIrrel_FueledM_def] >>
  bs_close [bs_inferIO, bs_whnf, bs_lift]
QED

Theorem bs_majorToCtor[local]:
  !mode eager env mode2 ee d recName isK rules major.
    CL_FueledM_ok (CL_majorToCtor_FueledM mode2 (CL_fueledFns mode eager env) ee d recName isK rules major)
Proof
  simp [Once CL_majorToCtor_FueledM_def] >>
  bs_close [bs_inferIO, bs_whnf, bs_defeq, bs_proofIrrel, bs_familyNeverZeroAt]
QED

Theorem bs_litMajorToCtor[local]:
  !mode eager env ee d e.
    CL_FueledM_ok (CL_litMajorToCtor_FueledM (CL_fueledFns mode eager env) ee d e)
Proof
  rpt gen_tac >> Cases_on ‘e’ >> TRY (rename1 ‘CL_Expr_lit l’ >> Cases_on ‘l’) >> simp [Once CL_litMajorToCtor_FueledM_def] >>
  bs_close [bs_whnf]
QED

Theorem bs_prepareMajor[local]:
  !mode eager env mode2 ee d recName isK rules major.
    CL_FueledM_ok (CL_prepareMajor_FueledM mode2 (CL_fueledFns mode eager env) ee d recName isK rules major)
Proof
  simp [Once CL_prepareMajor_FueledM_def] >>
  bs_close [bs_whnf, bs_majorToCtor, bs_litMajorToCtor]
QED

Theorem bs_projLitToCtor[local]:
  !mode eager env ee d e.
    CL_FueledM_ok (CL_projLitToCtor_FueledM (CL_fueledFns mode eager env) ee d e)
Proof
  rpt gen_tac >> Cases_on ‘e’ >> TRY (rename1 ‘CL_Expr_lit l’ >> Cases_on ‘l’) >> simp [Once CL_projLitToCtor_FueledM_def] >>
  bs_close [bs_whnf]
QED

Theorem bs_reduceProjCore[local]:
  !mode eager env mode2 ee d sn i e.
    CL_FueledM_ok (CL_reduceProjCore_FueledM mode2 (CL_fueledFns mode eager env) ee d sn i e)
Proof
  simp [Once CL_reduceProjCore_FueledM_def] >>
  bs_close [bs_projLitToCtor]
QED

Theorem bs_iotaRec[local]:
  !mode eager env mode2 ee d e.
    CL_FueledM_ok (CL_iotaRec_FueledM mode2 (CL_fueledFns mode eager env) ee d e)
Proof
  simp [Once CL_iotaRec_FueledM_def] >>
  bs_close [bs_prepareMajor, bs_iotaCaseAt, bs_lift, bs_defEqList, bs_iotaCertsFull, bs_iotaIndexOk]
QED

Theorem bs_appStep[local]:
  !mode eager env d k w a.
    (!e. CL_FueledM_ok (k e)) ==>
    CL_FueledM_ok (CL_appStep_FueledM mode (CL_fueledFns mode eager env) env d k w a)
Proof
  rpt strip_tac >> Cases_on ‘w’ >> simp [CL_appStep_FueledM_def] >>
  bs_close [bs_iotaRec]
QED

(* Lean: ConLeche.appStep_mono  Verify_BetaSpine.lean:484 *)
Theorem CL_appStep_mono:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (w:CL_Expr) (a:CL_Expr) (FF:num) (F':num) (k:CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except).
    (!(a0:CL_Expr). CL_FueledM_ok (k a0)) ==>
    (!(kF:CL_Expr -> (CL_CheckError, CL_Expr) CL_Except) (kF':CL_Expr -> (CL_CheckError, CL_Expr) CL_Except).
       (!(e:CL_Expr). k e FF = kF e) ==>
       (!(e:CL_Expr). k e F' = kF' e) ==>
       FF <= F' ==>
       (!(res:CL_Expr).
          CL_appStep_CheckM mode (CL_pureFns mode eager env FF) env d kF w a = CL_Except_ok res ==>
          CL_appStep_CheckM mode (CL_pureFns mode eager env F') env d kF' w a = CL_Except_ok res))
Proof
  rpt gen_tac >> strip_tac >> rpt (gen_tac ORELSE disch_tac) >>
  ‘CL_FueledM_ok (CL_appStep_FueledM mode (CL_fueledFns mode eager env) env d k w a)’
    by (irule bs_appStep >> first_assum ACCEPT_TAC) >>
  qpat_x_assum ‘!e. CL_FueledM_ok (k e)’ (fn hk =>
    let
      val th = MATCH_MP (Q.SPECL [‘mode’, ‘eager’, ‘env’, ‘d’, ‘k’] CL_appStep_atF) hk
      fun atFuel args h = Q.SPECL [‘w’, ‘a’] (MATCH_MP (Q.SPECL args th) h)
    in
      qpat_x_assum ‘!e. k e FF = kF e’ (fn h =>
        qpat_x_assum ‘!e. k e F' = kF' e’ (fn h' =>
          let
            val eq = atFuel [‘kF’, ‘FF’] h
            val eq' = atFuel [‘kF'’, ‘F'’] h'
          in
            qpat_x_assum ‘CL_appStep_CheckM _ _ _ _ _ _ _ = CL_Except_ok res’
              (assume_tac o REWRITE_RULE [GSYM eq]) >>
            ONCE_REWRITE_TAC [GSYM eq']
          end))
    end) >>
  qpat_x_assum ‘CL_FueledM_ok (CL_appStep_FueledM _ _ _ _ _ _ _)’
    (fn th => match_mp_tac (Q.SPECL [‘FF’, ‘F'’, ‘res’] (REWRITE_RULE [CL_FueledM_ok_def] th))) >>
  conj_tac >> first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.reduceProjCore_mono  Verify_BetaSpine.lean:494 *)
Theorem CL_reduceProjCore_mono:
  !(mode:CL_CheckMode) (eager:bool) (mi:CL_CheckMode) (env:CL_Env) (d:num) (sn:CL_Name) (i:num) (e:CL_Expr) (FF:num) (F':num).
    FF <= F' ==>
    (!(oo:CL_Expr option).
       CL_reduceProjCore_CheckM mi (CL_pureFns mode eager env FF) env d sn i e = CL_Except_ok oo ==>
       CL_reduceProjCore_CheckM mi (CL_pureFns mode eager env F') env d sn i e = CL_Except_ok oo)
Proof
  rpt gen_tac >>
  ‘CL_FueledM_ok (CL_reduceProjCore_FueledM mi (CL_fueledFns mode eager env) env d sn i e)’
    by MATCH_ACCEPT_TAC bs_reduceProjCore >>
  simp [GSYM CL_reduceProjCore_atF] >> fs [CL_FueledM_ok_def] >> metis_tac []
QED

(* Lean: ConLeche.iotaRec_mono  Verify_BetaSpine.lean:501 *)
Theorem CL_iotaRec_mono:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (d:num) (e:CL_Expr) (FF:num) (F':num).
    FF <= F' ==>
    (!(oo:CL_Expr option).
       CL_iotaRec_CheckM mode (CL_pureFns mode eager env FF) env d e = CL_Except_ok oo ==>
       CL_iotaRec_CheckM mode (CL_pureFns mode eager env F') env d e = CL_Except_ok oo)
Proof
  rpt gen_tac >>
  ‘CL_FueledM_ok (CL_iotaRec_FueledM mode (CL_fueledFns mode eager env) env d e)’
    by MATCH_ACCEPT_TAC bs_iotaRec >>
  simp [GSYM CL_iotaRec_atF] >> fs [CL_FueledM_ok_def] >> metis_tac []
QED

(* Lean: ConLeche.whnfCore_lam  Verify_BetaSpine.lean:508 *)
Theorem CL_whnfCore_lam:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (FF:num) (d:num) (ty:CL_Expr) (body:CL_Expr) (c:bool).
    CL_whnfCore mode eager env (FF + 1) d (CL_Expr_lam ty body) c = CL_Except_ok (CL_Expr_lam ty body)
Proof
  simp [CL_whnfCore_succ, CL_whnfCoreBody_CheckM_def]
QED

(* Lean: ConLeche.bind_ok  Verify_BetaSpine.lean:522 *)
Theorem CL_bind_ok:
  !(x:(CL_CheckError, 'alpha) CL_Except) (f:'alpha -> (CL_CheckError, 'beta) CL_Except) (b:'beta).
    CL_Except_bind x f = CL_Except_ok b ==> (?(a:'alpha). x = CL_Except_ok a /\ f a = CL_Except_ok b)
Proof
  simp [CL_Except_bind_ok]
QED

(* Lean: ConLeche.instList_lam  Verify_BetaSpine.lean:533 *)
Theorem CL_instList_lam:
  !(ty:CL_Expr) (body:CL_Expr) (acc:CL_Expr list).
    CL_Expr_instantiateList (CL_Expr_lam ty body) acc 0 =
      CL_Expr_lam (CL_Expr_instantiateList ty acc 0) (CL_Expr_instantiateList body acc 1)
Proof
  simp [CL_Expr_instantiateList_def]
QED

(* Lean: ConLeche.instList_cons0  Verify_BetaSpine.lean:540 *)
Theorem CL_instList_cons0:
  !(body:CL_Expr) (a:CL_Expr) (acc:CL_Expr list).
    CL_Expr_instantiateList body (a :: acc) 0 =
      CL_Expr_instantiate1 (CL_Expr_instantiateList body acc 1) a 0
Proof
  simp [CL_Expr_instantiateList_cons]
QED

(* Lean: ConLeche.instList_single  Verify_BetaSpine.lean:548 *)
Theorem CL_instList_single:
  !(body:CL_Expr) (a:CL_Expr). CL_Expr_instantiateList body [a] 0 = CL_Expr_instantiate1 body a 0
Proof
  simp [CL_instList_cons0, CL_Expr_instantiateList_nil]
QED

(* Lean: ConLeche.ok_bind  Verify_BetaSpine.lean:552 *)
Theorem CL_ok_bind:
  !(a:'alpha) (f:'alpha -> (CL_CheckError, 'beta) CL_Except). CL_Except_bind (CL_Except_ok a) f = f a
Proof
  simp [CL_Except_bind_def]
QED

(* Lean: ConLeche.whnfCore_app_split  Verify_BetaSpine.lean:556 *)
Theorem CL_whnfCore_app_split:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (c:bool) (d:num) (FF:num) (X:CL_Expr) (a:CL_Expr) (vres:CL_Expr).
    CL_whnfCore mode eager env FF d (CL_Expr_app X a) c = CL_Except_ok vres ==>
    (?(G:num) (w:CL_Expr).
       G < FF /\
       CL_whnfCore mode eager env G d X c = CL_Except_ok w /\
       CL_appStep_CheckM mode (CL_pureFns mode eager env G) env d
         (\(x:CL_Expr). CL_whnfCore mode eager env G d x c)
         w
         a =
         CL_Except_ok vres)
Proof
  rpt gen_tac >> Cases_on ‘FF’
  >- simp [CL_whnfCore_zero] >>
  simp [ADD1, CL_whnfCore_succ, CL_whnfCoreBody_app_CheckM, CL_Except_bind_ok] >>
  rpt strip_tac >>
  rename1 ‘(CL_pureFns mode eager env n).whnfCore c d X = CL_Except_ok ww’ >>
  ‘(\x. CL_whnfCore mode eager env n d x c) = (CL_pureFns mode eager env n).whnfCore c d’
    by simp [FUN_EQ_THM, CL_whnfCore_def] >>
  qexistsl_tac [‘n’, ‘ww’] >>
  pop_assum SUBST1_TAC >>
  rpt conj_tac >>
  FIRST [decide_tac >> NO_TAC,
         PURE_REWRITE_TAC [CL3_Kernel_TypeChecker_1Theory.CL_whnfCore_def] >>
           first_assum ACCEPT_TAC,
         first_assum ACCEPT_TAC]
QED
