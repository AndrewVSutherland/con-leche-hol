Theory CL3_Verify_InferLemmas_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Core CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env
  CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Level CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem CL_structEtaCertWith_success[local]:
  CL_Except_bind (CL_liftFueled_CheckM w lev)
    (\x. if x then CL_Except_bind p (\y. if y then q else CL_Except_ok F)
         else CL_Except_ok F) = CL_Except_ok T <=>
  lev = SOME T /\ p = CL_Except_ok T /\ q = CL_Except_ok T
Proof
  Cases_on ‘lev’ >> Cases_on ‘p’ >>
  simp [CL_liftFueled_CheckM_def, CL_Except_bind_simps] >>
  rpt (IF_CASES_TAC >> fs [])
QED

(* Lean: ConLeche.structEtaCertWith_inv  Verify_InferLemmas.lean:1656 *)
Theorem CL_structEtaCertWith_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (a:CL_Expr) (b:CL_Expr) (wtb:CL_Expr).
    CL_structEtaCertWithFueled mode eager env fuel d a b wtb = CL_Except_ok T ==>
    (?(c:CL_Name) (us:CL_Level list) (cvc:CL_ConstantVal) (cnP:num) (cnF:num) (cT:CL_Name) (TT:CL_Name) (us':CL_Level list) (cvT:CL_ConstantVal) (caps:CL_IndCaps) (tbl:CL_ProjTable).
       CL_Expr_getAppFn a = CL_Expr_const c us /\
       CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF cT) /\
       LENGTH (CL_Expr_getAppArgs a) = cnP + cnF /\
       CL_Expr_getAppFn wtb = CL_Expr_const TT us' /\
       CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) /\
       CL_Env_findTableQ env TT = SOME tbl /\
       caps.eta /\
       tbl.ctor = c /\
       LENGTH (CL_Expr_getAppArgs wtb) = tbl.numParams /\
       LENGTH us' = LENGTH cvT.levelParams /\
       cvc.levelParams = cvT.levelParams /\
       CL_Level_isEquivList us us' = SOME T /\
       CL_defEqListFueled mode eager env fuel d (TAKE tbl.numParams (CL_Expr_getAppArgs a))
         (CL_Expr_getAppArgs wtb) =
         CL_Except_ok T /\
       CL_defEqListFueled mode eager env fuel d (DROP tbl.numParams (CL_Expr_getAppArgs a))
         (CL_etaProjs TT b tbl.numFields) =
         CL_Except_ok T)
Proof
  rpt gen_tac >>
  simp [CL_structEtaCertWithFueled_def, CL_structEtaCertWith_CheckM_def,
        CL_defEqListFueled_def] >>
  rpt ((BasicProvers.TOP_CASE_TAC ORELSE IF_CASES_TAC) >>
       fs [CL_structEtaCertWith_success]) >>
  strip_tac >> metis_tac []
QED
