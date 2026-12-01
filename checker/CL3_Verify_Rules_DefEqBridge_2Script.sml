Theory CL3_Verify_Rules_DefEqBridge_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_Env CLT_Rules_Rel CLT_Kernel_CoreDefs
  CLT3_Kernel_Core CL3_Kernel_TypeChecker_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Rules_Certs_1 CL3_Verify_Rules_Certs_2 CL3_Kernel_CoreDefs_1
  CL3_Verify_Rules_Defs_1 CL3_Verify_Rules_DefEqBridge_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Rules.lazyDeltaStep_bridge  Verify_Rules_DefEqBridge.lean:246 *)
Theorem CL_Rules_lazyDeltaStep_bridge:
  !(eager:bool) (env:CL_Env) (fuel:num).
    CL_Rules_WhnfCoreBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_DefEqBridge CL_CheckMode_verified eager env fuel ==>
    CL_Rules_InferBridge CL_CheckMode_verified eager env fuel ==>
    (!(d:num) (a:CL_Expr) (b:CL_Expr) (r:CL_DeltaStep).
       CL_lazyDeltaStepFueled CL_CheckMode_verified eager env fuel d a b = CL_Except_ok r ==>
       CL_Rules_StepSound env d a b r)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >> rpt gen_tac >>
  simp [CL_lazyDeltaStepFueled_def, CL_lazyDeltaStep_CheckM_def,
        CL3_Verify_Knot_2Theory.CL_whnfCore_def,
        GSYM CL_tryUnfoldProjAppFueled_def, GSYM CL_deltaQuickFueled_def,
        GSYM CL_defeqSpineFueled_def] >>
  Cases_on `CL_unfoldableHead env a` >> Cases_on `CL_unfoldableHead env b` >>
  simp [CL_Except_bind_ok, CL_Rules_StepSound_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs [CL_Except_bind_ok, CL_Rules_StepSound_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs [CL_Rules_StepSound_def] >>
  metis_tac [CL_Rules_deltaQuick_bridge, CL_Rules_unfold_bridge,
             CL_Rules_tryUnfoldProjApp_bridge, CL_Rules_defeqSpine_bridge,
             CL_Rules_Red_refl]
QED
