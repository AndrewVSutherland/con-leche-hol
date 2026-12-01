Theory CL3_Verify_Rules_DefEqBridge_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Rules_Rel CLT3_Kernel_Core CLT_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_Env CLT_Kernel_ExprOps
  CL3_Kernel_TypeChecker_1 CL3_Verify_Rules_Defs_1 CL3_Rules_Derived_1 CL3_Rules_Derived_2 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_Rules_RedBridge_1
  CL3_Verify_Rules_RedBridge_2 CL3_Verify_Rules_RedBridge_3 CL3_Verify_Rules_DefEqBridge_1
  CL3_Verify_Rules_DefEqBridge_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Rules.LazySound  Verify_Rules_DefEqBridge.lean:360 *)
Definition CL_Rules_LazySound_def:
  ((CL_Rules_LazySound : CL_Env -> num -> CL_Expr -> CL_Expr -> CL_LazyRes -> bool) (env:CL_Env) (d:num)
     (a:CL_Expr)
     (b:CL_Expr)
     (CL_LazyRes_verdict v) <=>
     v ==> CL_Rules_DefEq env d a b) /\
  ((CL_Rules_LazySound : CL_Env -> num -> CL_Expr -> CL_Expr -> CL_LazyRes -> bool) (env:CL_Env) (d:num)
     (a:CL_Expr)
     (b:CL_Expr)
     (CL_LazyRes_unknown a1 b1) <=>
     CL_Rules_Red env d a a1 /\ CL_Rules_Red env d b b1)
End

Theorem guarded_reduceNat_sound[local]:
  CL_Rules_WhnfBridge mu eager env fuel ==>
  (if guard then CL_reduceNatFueled mu eager env fuel d a
   else CL_Except_ok NONE) = CL_Except_ok (SOME a2) ==>
  CL_Rules_Red env d a a2
Proof
  Cases_on ‘guard’ >> simp [] >> metis_tac [CL_Rules_reduceNat_bridge]
QED

(* Lean: ConLeche.Rules.lazyDeltaReduction_bridge  Verify_Rules_DefEqBridge.lean:367 *)
Theorem CL_Rules_lazyDeltaReduction_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfCoreBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_WhnfBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferBridge CL_CheckMode_verified eager env fuel ==>
    (!(d:num) (n:num) (a:CL_Expr) (b:CL_Expr) (r:CL_LazyRes).
       CL_lazyDeltaReductionFueled CL_CheckMode_verified eager env fuel d n a b = CL_Except_ok r ==>
       CL_Rules_LazySound env d a b r)
Proof
  let
    fun bind_ok name =
      qpat_x_assum ‘CL_Except_bind _ _ = CL_Except_ok _’
        (qx_choose_then name strip_assume_tac o
         REWRITE_RULE [Once CL_Except_bind_ok]);
    val verdict = Cases_on ‘v:bool’ >> gvs [CL_Rules_LazySound_def];
  in
    rpt gen_tac >> rpt disch_tac >> gen_tac >> Induct_on ‘n’
    >- simp [CL_lazyDeltaReductionFueled_def, CL_lazyDeltaReduction_CheckM_def] >>
    rpt gen_tac >>
    ONCE_REWRITE_TAC [CL_lazyDeltaReductionFueled_def] >>
    ONCE_REWRITE_TAC [CL_lazyDeltaReduction_CheckM_def] >>
    REWRITE_TAC [GSYM CL_defeqOffsetFueled_def, GSYM CL_reduceNatFueled_def,
                 GSYM CL_isDefEqCore_def, GSYM CL_lazyDeltaStepFueled_def,
                 GSYM CL_lazyDeltaReductionFueled_def] >>
    disch_tac >> bind_ok ‘offset’ >> Cases_on ‘offset’ >> gvs []
    >- (
      bind_ok ‘left’ >> Cases_on ‘left’ >> gvs []
      >- (
        bind_ok ‘right’ >> Cases_on ‘right’ >> gvs []
        >- (
          bind_ok ‘step’ >>
          ‘CL_Rules_StepSound env d a b step’ by
            metis_tac [CL_Rules_lazyDeltaStep_bridge] >>
          Cases_on ‘step’ >> gvs [CL_Rules_StepSound_def, CL_Rules_LazySound_def] >~
          [‘CL_Rules_LazySound _ _ _ _ r’] >- (
            first_x_assum (drule_then assume_tac) >>
            Cases_on ‘r’ >> fs [CL_Rules_LazySound_def] >>
            metis_tac [CL_Rules_DefEq_redBoth, CL_Rules_Red_trans]) >>
          simp [CL_Rules_Red_refl]) >>
        bind_ok ‘v’ >> verdict >>
        metis_tac [guarded_reduceNat_sound, CL_Rules_DefEqBridge_def, CL_Rules_DefEq_redR]) >>
      bind_ok ‘v’ >> verdict >>
      metis_tac [guarded_reduceNat_sound, CL_Rules_DefEqBridge_def, CL_Rules_DefEq_redL]) >>
    rename1 ‘CL_Rules_LazySound _ _ _ _ (CL_LazyRes_verdict v)’ >> verdict >>
    metis_tac [CL_Rules_defeqOffset_bridge]
  end
QED
