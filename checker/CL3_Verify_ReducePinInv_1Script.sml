Theory CL3_Verify_ReducePinInv_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_Name CLT3_Kernel_Env CLT3_Kernel_TrustAxioms
  CLT_Kernel_Env CL3_Kernel_TrustAxioms_1 CL3_Kernel_TypeChecker_1 CL3_Kernel_Checker_1
  CL3_Kernel_CheckerBase_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.checkReducePin_inv  Verify_ReducePinInv.lean:31 *)
Theorem CL_Verify_checkReducePin_inv:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (env2:CL_Env) (c:CL_Name) (value:CL_Expr).
    CL_checkReducePin_CheckM (CL_fueledOps mode FF) env env2 c value = CL_Except_ok () ==>
    CL_reduceStoredOk env2 c /\
    CL_reduceElemOk env c /\
    CL_reducePinGuard env c /\
    CL_isDefEqCore mode F env FF 0 value (CL_reduceDeclPin c) = CL_Except_ok T /\
    CL_isDefEqCore mode F env FF 1 (CL_Expr_app value (CL_reduceCertVar c)) (CL_reduceCertVar c) =
      CL_Except_ok T
Proof
  rpt gen_tac >>
  simp [CL_checkReducePin_CheckM_def, CL_fueledOps_def] >>
  Cases_on `CL_reduceStoredOk env2 c` >>
  Cases_on `CL_reduceElemOk env c` >>
  Cases_on `CL_reducePinGuard env c` >>
  simp [CL_Except_bind_ok, AllCaseEqs()]
QED
