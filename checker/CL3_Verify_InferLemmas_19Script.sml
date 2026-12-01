Theory CL3_Verify_InferLemmas_19
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_CoreDefs CLT3_Kernel_Core
  CL3_Kernel_TypeChecker_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Kernel_CoreDefs_1 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3
  CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7
  CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11
  CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15
  CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.lazyDeltaStep_pres  Verify_InferLemmas.lean:2799 *)
Theorem CL_lazyDeltaStep_pres:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (P:CL_Expr -> bool).
    (!(x:CL_Expr) (y:CL_Expr). CL_unfoldDefinition env x = SOME y ==> P x ==> P y) ==>
    (!(c:bool) (x:CL_Expr) (y:CL_Expr).
       CL_whnfCore mode eager env fuel d x c = CL_Except_ok y ==> P x ==> P y) ==>
    (!(a:CL_Expr) (b:CL_Expr) (a':CL_Expr) (b':CL_Expr).
       CL_lazyDeltaStepFueled mode eager env fuel d a b = CL_Except_ok (CL_DeltaStep_cont a' b') ==>
       P a ==>
       P b ==>
       P a' /\ P b')
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  ‘!x y z. CL_whnfCore mode eager env fuel d y T = CL_Except_ok z ==>
           CL_unfoldDefinition env x = SOME y ==> P x ==> P z’
    by metis_tac [] >>
  ‘!x y. CL_tryUnfoldProjAppFueled mode eager env fuel d x =
           CL_Except_ok (SOME y) ==> P x ==> P y’ by
    (rpt gen_tac >>
     simp [CL_tryUnfoldProjAppFueled_def, CL_tryUnfoldProjApp_CheckM_def,
           CL3_Verify_Knot_2Theory.CL_whnfCore_def] >>
     IF_CASES_TAC >> simp [CL_Except_bind_ok] >>
     simp [COND_RAND, COND_RATOR] >> metis_tac []) >>
  POP_ASSUM (fn proj_pres => POP_ASSUM (fn unfold_pres => POP_ASSUM_LIST (K (
    rpt gen_tac >>
    PURE_REWRITE_TAC [CL_lazyDeltaStepFueled_def, CL_lazyDeltaStep_CheckM_def,
                      CL3_Verify_Knot_2Theory.CL_whnfCore_def] >>
    PURE_REWRITE_TAC [GSYM CL_tryUnfoldProjAppFueled_def, GSYM CL_deltaQuickFueled_def] >>
    Cases_on ‘CL_unfoldableHead env a’ >> Cases_on ‘CL_unfoldableHead env b’ >> simp [] >>
    Cases_on ‘CL_ReducibilityHint_lt (CL_headHint env b) (CL_headHint env a)’ >>
    Cases_on ‘CL_ReducibilityHint_lt (CL_headHint env a) (CL_headHint env b)’ >>
    Cases_on ‘CL_unfoldDefinition env a’ >> Cases_on ‘CL_unfoldDefinition env b’ >>
    Cases_on ‘CL_ReducibilityHint_sameRegular (CL_headHint env a) (CL_headHint env b) /\
              CL_sameConstHeads a b’ >>
    simp [CL_Except_bind_ok, CaseEq "option", COND_RAND, COND_RATOR] >>
    rpt strip_tac >>
    drule CL_deltaQuick_cont >> strip_tac >> gvs [] >>
    FIRST [drule_all_then ACCEPT_TAC unfold_pres,
           drule_all_then ACCEPT_TAC proj_pres]))))
QED
