Theory CL3_Verify_InferLemmas_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_Env CLT_Kernel_Name CLT_Kernel_ExprOps
  CLT_Kernel_Level CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1 CL3_Kernel_Core_2 CL3_Verify_Knot_1
  CL3_Verify_Knot_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3
  CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7
  CL3_Verify_InferLemmas_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.defEqList_step_inv  Verify_InferLemmas.lean:1363 *)
Theorem CL_defEqList_step_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (a:CL_Expr) (b:CL_Expr) (ass:CL_Expr list) (bs:CL_Expr list).
    CL_defEqListFueled mode eager env fuel d (a :: ass) (b :: bs) = CL_Except_ok T ==>
    CL_isDefEqCore mode eager env fuel d a b = CL_Except_ok T /\
    CL_defEqListFueled mode eager env fuel d ass bs = CL_Except_ok T
Proof
  simp [CL_defEqListFueled_def, Once CL_defEqList_CheckM_def,
        GSYM CL_isDefEqCore_def, CL_Except_bind_ok] >>
  simp [AllCaseEqs()] >> metis_tac []
QED

(* Lean: ConLeche.defeqSpine_inv  Verify_InferLemmas.lean:1383 *)
Theorem CL_defeqSpine_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (a:CL_Expr) (b:CL_Expr).
    CL_defeqSpineFueled mode eager env fuel d a b = CL_Except_ok T ==>
    (?(n:CL_Name) (us:CL_Level list) (us':CL_Level list).
       CL_Expr_getAppFn a = CL_Expr_const n us /\
       CL_Expr_getAppFn b = CL_Expr_const n us' /\
       LENGTH (CL_Expr_getAppArgs a) = LENGTH (CL_Expr_getAppArgs b) /\
       CL_Level_isEquivList us us' = SOME T /\
       CL_defEqListFueled mode eager env fuel d (REVERSE (CL_Expr_getAppArgs a))
         (REVERSE (CL_Expr_getAppArgs b)) =
         CL_Except_ok T)
Proof
  rpt gen_tac >>
  simp [CL_defeqSpineFueled_def, CL_defeqSpine_CheckM_def,
        GSYM CL_defEqListFueled_def] >>
  Cases_on `CL_Expr_getAppFn a` >> simp [] >>
  Cases_on `CL_Expr_getAppFn b` >> simp [] >>
  IF_CASES_TAC >> gvs [] >>
  rpt CASE_TAC >> gvs []
QED

(* Lean: ConLeche.iotaCertsFull_step_inv  Verify_InferLemmas.lean:1425 *)
Theorem CL_iotaCertsFull_step_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (ty:CL_Expr) (body:CL_Expr) (arg:CL_Expr) (rest:CL_Expr list).
    CL_iotaCertsFullFueled mode eager env fuel d (CL_Expr_forallE ty body) (arg :: rest) = CL_Except_ok T ==>
    (?(ta:CL_Expr).
       CL_inferTypeCore mode eager env fuel d arg = CL_Except_ok ta /\
       CL_isDefEqCore mode eager env fuel d ta ty = CL_Except_ok T /\
       CL_iotaCertsFullFueled mode eager env fuel d (CL_Expr_instantiate1 body arg 0) rest = CL_Except_ok T)
Proof
  simp [CL_iotaCertsFullFueled_def, Once CL_iotaCertsFull_CheckM_def,
        GSYM CL_inferTypeCore_def, GSYM CL_isDefEqCore_def, CL_Except_bind_ok] >>
  simp [AllCaseEqs()] >> metis_tac []
QED
