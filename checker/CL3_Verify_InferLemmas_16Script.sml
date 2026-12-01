Theory CL3_Verify_InferLemmas_16
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_CoreDefs CLT_Kernel_Basis_Names CLT_Kernel_Expr CLT_Kernel_Name
  CL_Verify_InferLemmas_2 CLT3_Kernel_Env CLT_Kernel_Env CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.reduceNat_inv  Verify_InferLemmas.lean:2472 *)
Theorem CL_reduceNat_inv:
  !(mode:CL_CheckMode) (eager:bool) (env:CL_Env) (fuel:num) (d:num) (e:CL_Expr) (e2:CL_Expr).
    CL_reduceNatFueled mode eager env fuel d e = CL_Except_ok (SOME e2) ==>
    (?(n:num). e2 = CL_Expr_lit (CL_Literal_natVal n)) \/ (?(bn:CL_Name). e2 = CL_Expr_const bn [])
Proof
  simp [CL_reduceNatFueled_def] >>
  rpt gen_tac >> Cases_on ‘e’ >> simp [CL_reduceNat_CheckM_def] >>
  rename1 ‘CL_reduceNat_CheckM _ _ _ (CL_Expr_app hd b)’ >>
  Cases_on ‘hd’ >> simp [CL_reduceNat_CheckM_def] >-
   (rename1 ‘CL_reduceNat_CheckM _ _ _ (CL_Expr_app (CL_Expr_const c us) b)’ >>
    Cases_on ‘us’ >> simp [CL_reduceNat_CheckM_def] >>
    IF_CASES_TAC >> simp [CL_Except_bind_ok] >>
    disch_then (Q.X_CHOOSE_THEN ‘v’ strip_assume_tac) >>
    Cases_on ‘CL_rawNatLitQ v’ >> gvs []) >>
  rename1 ‘CL_reduceNat_CheckM _ _ _ (CL_Expr_app (CL_Expr_app hd a) b)’ >>
  Cases_on ‘hd’ >> simp [CL_reduceNat_CheckM_def] >>
  rename1 ‘CL_reduceNat_CheckM _ _ _ (CL_Expr_app (CL_Expr_app (CL_Expr_const c us) a) b)’ >>
  Cases_on ‘us’ >> simp [CL_reduceNat_CheckM_def] >>
  IF_CASES_TAC >> simp [CL_Except_bind_ok] >>
  disch_then (Q.X_CHOOSE_THEN ‘v1’ strip_assume_tac) >>
  Cases_on ‘CL_rawNatLitQ v1’ >> gvs [CL_Except_bind_ok] >>
  BasicProvers.EVERY_CASE_TAC >> gvs [] >>
  metis_tac [CL_natOpResult_shape]
QED
