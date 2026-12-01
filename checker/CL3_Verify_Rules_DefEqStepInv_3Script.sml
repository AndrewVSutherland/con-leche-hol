Theory CL3_Verify_Rules_DefEqStepInv_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Error CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2
  CL3_Verify_Rules_DefEqStepInv_1 CL3_Verify_Rules_DefEqStepInv_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Rules.defeqLazy_inv  Verify_Rules_DefEqStepInv.lean:302 *)
Theorem CL_Rules_defeqLazy_inv:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (a:CL_Expr) (b:CL_Expr).
    CL_defeqLazyFueled mu eager env fuel d a b = CL_Except_ok T ==>
    CL_quickDefEqFueled mu eager env fuel d a b = CL_Except_ok (SOME T) \/
    CL_propIrrelFueled mu eager env fuel d a b = CL_Except_ok T \/
    (?(a':CL_Expr) (b':CL_Expr).
       CL_whnfCore mu eager env fuel d a T = CL_Except_ok a' /\
       CL_whnfCore mu eager env fuel d b T = CL_Except_ok b' /\
       (CL_quickDefEqFueled mu eager env fuel d a' b' = CL_Except_ok (SOME T) \/
        CL_lazyDeltaReductionFueled mu eager env fuel d CL_defeqLoopFuel a' b' =
          CL_Except_ok (CL_LazyRes_verdict T) \/
        (?(a1:CL_Expr) (b1:CL_Expr).
           CL_lazyDeltaReductionFueled mu eager env fuel d CL_defeqLoopFuel a' b' =
             CL_Except_ok (CL_LazyRes_unknown a1 b1) /\
           (CL_defeqProjPairFueled mu eager env fuel d a1 b1 = CL_Except_ok T \/
            CL_defeqStuckFueled mu eager env fuel d a1 b1 = CL_Except_ok T \/
            (?(a2:CL_Expr) (b2:CL_Expr).
               CL_whnfCore mu eager env fuel d a1 F = CL_Except_ok a2 /\
               CL_whnfCore mu eager env fuel d b1 F = CL_Except_ok b2 /\
               CL_isDefEqCore mu eager env fuel d a2 b2 = CL_Except_ok T)))))
Proof
  let
    val bind_step = qpat_x_assum ‘CL_Except_bind _ _ = CL_Except_ok T’
      (strip_assume_tac o SIMP_RULE (srw_ss()) [Once CL_Except_bind_ok])
    val split_run = qpat_x_assum ‘(if _ then _ else _) = CL_Except_ok T’ mp_tac >>
      IF_CASES_TAC >> disch_tac >> fs []
  in
    simp [CL_defeqLazyFueled_def, CL_defeqLazy_CheckM_def,
          CL_quickDefEqFueled_def, CL_propIrrelFueled_def,
          CL_lazyDeltaReductionFueled_def, CL_defeqProjPairFueled_def,
          CL_defeqStuckFueled_def, CL3_Kernel_TypeChecker_1Theory.CL_whnfCore_def,
          CL_isDefEqCore_def] >>
    rpt gen_tac >> disch_tac >>
    bind_step >> rename1 ‘CL_quickDefEq_CheckM _ _ _ a b = CL_Except_ok q0’ >>
    Cases_on ‘q0’ >> fs [] >>
    bind_step >> rename1 ‘CL_propIrrel_CheckM _ _ _ a b = CL_Except_ok r’ >>
    Cases_on ‘r’ >> fs [] >>
    bind_step >> rename1 ‘_.whnfCore T d a = CL_Except_ok aa’ >>
    bind_step >> rename1 ‘_.whnfCore T d b = CL_Except_ok bb’ >>
    rpt disj2_tac >> qexistsl_tac [‘aa’, ‘bb’] >> simp [] >>
    bind_step >> rename1 ‘CL_quickDefEq_CheckM _ _ _ aa bb = CL_Except_ok q1’ >>
    Cases_on ‘q1’ >> fs [] >>
    bind_step >> rename1 ‘CL_lazyDeltaReduction_CheckM _ _ _ _ _ _ aa bb = CL_Except_ok lr’ >>
    Cases_on ‘lr’ >> fs [] >>
    rename1 ‘CL_lazyDeltaReduction_CheckM _ _ _ _ _ _ aa bb = CL_Except_ok (CL_LazyRes_unknown a1 b1)’ >>
    bind_step >> rename1 ‘CL_defeqProjPair_CheckM _ _ _ _ a1 b1 = CL_Except_ok rp’ >>
    Cases_on ‘rp’ >> fs [] >>
    split_run >>
    bind_step >> rename1 ‘_.whnfCore F d a1 = CL_Except_ok a2’ >>
    bind_step >> rename1 ‘_.whnfCore F d b1 = CL_Except_ok b2’ >>
    split_run >>
    rpt disj2_tac >> qexistsl_tac [‘a2’, ‘b2’] >> simp []
  end
QED
