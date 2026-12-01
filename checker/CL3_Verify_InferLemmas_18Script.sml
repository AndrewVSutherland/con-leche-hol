Theory CL3_Verify_InferLemmas_18
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_Env CLT_Verify_EnvWF CLT_Verify_Shift
  CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Name CL_Verify_Shift_1 CLT_Kernel_ExprOps
  CL_Verify_StrLitExpr_1 CLT3_Kernel_Core CL3_Kernel_TypeChecker_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.whnfCore_WScoped  Verify_InferLemmas.lean:2725 *)
Theorem CL_whnfCore_WScoped:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d:num) (e:CL_Expr) (e':CL_Expr) (c:bool).
       CL_whnfCore mode eager env fuel d e c = CL_Except_ok e' ==>
       CL_Expr_WScoped d e ==>
       CL_Expr_WScoped d e')
Proof
  metis_tac [CL_whnfPres_WScoped]
QED

(* Lean: ConLeche.whnf_WScoped  Verify_InferLemmas.lean:2731 *)
Theorem CL_whnf_WScoped:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d:num) (e:CL_Expr) (e':CL_Expr).
       CL_whnf mode eager env fuel d e = CL_Except_ok e' ==> CL_Expr_WScoped d e ==> CL_Expr_WScoped d e')
Proof
  metis_tac [CL_whnfPres_WScoped]
QED

(* Lean: ConLeche.prepareMajorFueled_WScoped  Verify_InferLemmas.lean:2737 *)
Theorem CL_prepareMajorFueled_WScoped:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env).
    CL_EnvWF env ==>
    (!(fuel:num) (d:num) (recName:CL_Name) (isK:bool) (rules:CL_RecRule list) (a:CL_Expr) (m:CL_Expr).
       CL_prepareMajorFueled mode eager env fuel d recName isK rules a = CL_Except_ok m ==>
       CL_Expr_WScoped d a ==>
       CL_Expr_WScoped d m)
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_prepareMajorFueled _ _ _ _ _ _ _ _ _ = _`
    (fn th => qspec_then `CL_Expr_WScoped d` mp_tac (MATCH_MP CL_prepareMajorFueled_ind th)) >>
  impl_tac >- (rpt strip_tac >> metis_tac [CL_whnf_WScoped]) >>
  impl_tac >-
    (rpt strip_tac >> drule_then
       (DISJ_CASES_THEN2 SUBST_ALL_TAC strip_assume_tac) CL_litMajorToCtorFueled_inv
     >- (irule CL_litToCtorIfNat_WScoped >> first_assum ACCEPT_TAC)
     >> drule_then (drule_then irule) CL_whnf_WScoped
     >> simp [CL_strLitToConstructor_WScoped]) >>
  impl_tac >-
    (rpt strip_tac >> drule_then
       (DISJ_CASES_THEN2 SUBST_ALL_TAC (assume_tac o CONJUNCT1)) CL_majorToCtor_inv
     >> FIRST [first_assum ACCEPT_TAC, drule_then ACCEPT_TAC CL_Expr_WScoped_of_wscopedB]) >>
  simp []
QED

(* Lean: ConLeche.natPred?_WScoped  Verify_InferLemmas.lean:2755 *)
Theorem CL_natPredQ_WScoped:
  !(d:num) (e:CL_Expr) (x:CL_Expr).
    CL_Expr_natPredQ e = SOME x ==> CL_Expr_WScoped d e ==> CL_Expr_WScoped d x
Proof
  rpt gen_tac >> Cases_on `e` >> simp [CL_Expr_natPredQ_def] >~
    [`CL_Expr_natPredQ (CL_Expr_app f _)`] >-
    (Cases_on `f` >> simp [CL_Expr_natPredQ_def] >>
     rename1 `CL_Expr_natPredQ (CL_Expr_app (CL_Expr_const _ us) _)` >>
     Cases_on `us` >> rw [CL_Expr_natPredQ_def, CL_Expr_WScoped_def] >> gvs []) >>
  rename1 `CL_Expr_natPredQ (CL_Expr_lit l)` >>
  Cases_on `l` >> simp [CL_Expr_natPredQ_def] >>
  rename1 `CL_Expr_natPredQ (CL_Expr_lit (CL_Literal_natVal n))` >>
  Cases_on `n` >> rw [CL_Expr_natPredQ_def, CL_Expr_WScoped_def] >>
  simp [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.deltaQuick_cont  Verify_InferLemmas.lean:2782 *)
Theorem CL_deltaQuick_cont:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (x:CL_Expr) (y:CL_Expr) (a':CL_Expr) (b':CL_Expr).
    CL_deltaQuickFueled mode eager env fuel d x y = CL_Except_ok (CL_DeltaStep_cont a' b') ==>
    a' = x /\ b' = y
Proof
  rw [CL_deltaQuickFueled_def, CL_deltaQuick_CheckM_def, CL_Except_bind_ok] >>
  rename1 `CL_quickDefEq_CheckM _ _ _ _ _ = CL_Except_ok o1` >>
  Cases_on `o1` >> gvs [] >>
  rename1 `CL_quickDefEq_CheckM _ _ _ _ _ = CL_Except_ok (SOME b)` >>
  Cases_on `b` >> gvs []
QED
