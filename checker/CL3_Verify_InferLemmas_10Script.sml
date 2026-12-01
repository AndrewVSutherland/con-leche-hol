Theory CL3_Verify_InferLemmas_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Level CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env
  CLT3_Kernel_PropRead CLT3_Kernel_Core CLT_Kernel_PropRead CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.propIrrel_inv  Verify_InferLemmas.lean:1454 *)
Theorem CL_propIrrel_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (a:CL_Expr) (b:CL_Expr).
    CL_propIrrelFueled mode eager env fuel d a b = CL_Except_ok T ==>
    CL_isProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) a /\
    CL_isProofFast (CL_Env_findQ env) (CL_Env_findTableQ env) b \/
    (?(ta:CL_Expr) (sta:CL_Expr) (uT:CL_Level) (tb:CL_Expr) (stb:CL_Expr) (vT:CL_Level).
       CL_inferTypeIO mode eager env fuel d a = CL_Except_ok ta /\
       CL_inferTypeIO mode eager env fuel d ta = CL_Except_ok sta /\
       CL_whnf mode eager env fuel d sta = CL_Except_ok (CL_Expr_sort uT) /\
       CL_Level_isEquiv uT CL_Level_zero = SOME T /\
       CL_inferTypeIO mode eager env fuel d b = CL_Except_ok tb /\
       CL_inferTypeIO mode eager env fuel d tb = CL_Except_ok stb /\
       CL_whnf mode eager env fuel d stb = CL_Except_ok (CL_Expr_sort vT) /\
       CL_Level_isEquiv vT CL_Level_zero = SOME T)
Proof
  rpt gen_tac >>
  simp [CL_propIrrelFueled_def, CL_propIrrel_CheckM_def,
        GSYM CL_inferTypeIO_def, GSYM CL3_Kernel_TypeChecker_1Theory.CL_whnf_def] >>
  IF_CASES_TAC >> simp [] >>
  IF_CASES_TAC >> simp [] >>
  simp [CL_Except_bind_ok] >> strip_tac >>
  rename1 ‘CL_whnf mode eager env fuel d sta = CL_Except_ok wa’ >>
  Cases_on ‘wa’ >> fs [CL_Except_bind_ok] >>
  rename1 ‘CL_whnf mode eager env fuel d sta = CL_Except_ok (CL_Expr_sort uT)’ >>
  Cases_on ‘CL_Level_isEquiv uT CL_Level_zero’ >>
  fs [CL_liftFueled_CheckM_def] >>
  rename1 ‘CL_whnf mode eager env fuel d stb = CL_Except_ok wb’ >>
  Cases_on ‘wb’ >> fs [CL_Except_bind_ok] >>
  rename1 ‘CL_whnf mode eager env fuel d stb = CL_Except_ok (CL_Expr_sort vT)’ >>
  Cases_on ‘CL_Level_isEquiv vT CL_Level_zero’ >>
  fs [CL_liftFueled_CheckM_def] >> metis_tac []
QED
