Theory CL3_Verify_InferLemmas_20
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_CoreDefs CLT3_Kernel_Core CLT_Kernel_Env
  CLT_Kernel_ExprOps CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Knot_1
  CL3_Verify_Knot_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3
  CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7
  CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11
  CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15
  CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem lazyDelta_unknown_offset[local]:
  CL_Except_bind m (\r. case r of NONE => k
                       | SOME v => CL_Except_ok (CL_LazyRes_verdict v)) =
    CL_Except_ok (CL_LazyRes_unknown a b) <=>
  m = CL_Except_ok NONE /\ k = CL_Except_ok (CL_LazyRes_unknown a b)
Proof
  simp [CL_Except_bind_ok, AllCaseEqs()]
QED

Theorem lazyDelta_unknown_nat[local]:
  CL_Except_bind m (\r. case r of NONE => k
                       | SOME x => CL_Except_bind (f x)
                                      (\v. CL_Except_ok (CL_LazyRes_verdict v))) =
    CL_Except_ok (CL_LazyRes_unknown a b) <=>
  m = CL_Except_ok NONE /\ k = CL_Except_ok (CL_LazyRes_unknown a b)
Proof
  simp [CL_Except_bind_ok, AllCaseEqs()]
QED

(* Lean: ConLeche.lazyDeltaReduction_pres  Verify_InferLemmas.lean:2912 *)
Theorem CL_lazyDeltaReduction_pres:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (P:CL_Expr -> bool).
    (!(x:CL_Expr) (y:CL_Expr). CL_unfoldDefinition env x = SOME y ==> P x ==> P y) ==>
    (!(c:bool) (x:CL_Expr) (y:CL_Expr).
       CL_whnfCore mode eager env fuel d x c = CL_Except_ok y ==> P x ==> P y) ==>
    (!(n:num) (a:CL_Expr) (b:CL_Expr) (a1:CL_Expr) (b1:CL_Expr).
       CL_lazyDeltaReductionFueled mode eager env fuel d n a b = CL_Except_ok (CL_LazyRes_unknown a1 b1) ==>
       P a ==>
       P b ==>
       P a1 /\ P b1)
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  simp [CL_lazyDeltaReductionFueled_def] >>
  Induct_on ‘n’
  >- simp [CL_lazyDeltaReduction_CheckM_def] >>
  rpt gen_tac >>
  simp [Once CL_lazyDeltaReduction_CheckM_def, lazyDelta_unknown_offset,
        lazyDelta_unknown_nat] >>
  simp [CL_Except_bind_ok, AllCaseEqs()] >>
  disch_then (mp_tac o List.last o CONJUNCTS) >>
  rpt (disch_then strip_assume_tac) >>
  rpt BasicProvers.VAR_EQ_TAC >>
  TRY (conj_tac >> first_assum ACCEPT_TAC) >>
  sg ‘P a' /\ P b'’ >-
    (mp_tac (REWRITE_RULE [CL_lazyDeltaStepFueled_def]
       (Q.SPECL [‘mode’, ‘eager’, ‘env’, ‘fuel’, ‘d’, ‘P’] CL_lazyDeltaStep_pres)) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [‘a’, ‘b’, ‘a'’, ‘b'’] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then ACCEPT_TAC) >>
  qpat_x_assum ‘!a b a1 b1. _’ (qspecl_then [‘a'’, ‘b'’, ‘a1’, ‘b1’] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then ACCEPT_TAC
QED
