Theory CL3_Verify_Rules_DefEqStepInv_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Core CLT3_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Error CL_Kernel_Expr_2
  CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2
  CL3_Kernel_CoreDefs_1 CL3_Verify_Rules_DefEqStepInv_1 CL3_Verify_Rules_DefEqStepInv_2
  CL3_Verify_Rules_DefEqStepInv_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Rules.defeqBody_inv  Verify_Rules_DefEqStepInv.lean:408 *)
Theorem CL_Rules_defeqBody_inv:
  !(mu:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (a:CL_Expr) (b:CL_Expr).
    CL_defeqBody_CheckM mu eager (CL_pureFns mu eager env fuel) env d a b = CL_Except_ok T ==>
    a = b \/
    (?(w:CL_Expr).
       CL_whnf mu eager env fuel d a = CL_Except_ok w /\
       CL_defeqLazyFueled mu eager env fuel d w b = CL_Except_ok T) \/
    (?(w:CL_Expr).
       CL_whnf mu eager env fuel d b = CL_Except_ok w /\
       CL_defeqLazyFueled mu eager env fuel d a w = CL_Except_ok T) \/
    CL_defeqLazyFueled mu eager env fuel d a b = CL_Except_ok T
Proof
  rpt gen_tac >>
  Cases_on `a = b` >> simp [CL_defeqBody_CheckM_def] >>
  simp [CL3_Kernel_TypeChecker_1Theory.CL_whnf_def, CL_defeqLazyFueled_def,
        CL_Except_bind_ok, AllCaseEqs()] >>
  metis_tac []
QED
