Theory CL3_Verify_Inductives_NfMemberFree_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_CoreDefs CLT_Kernel_Basis_Names CLT_Kernel_Expr CLT_Kernel_Name
  CL_Verify_InferLemmas_2 CLT3_Kernel_Env CLT_Kernel_Env CL3_Kernel_TypeChecker_1 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Knot_1 CL3_Verify_Knot_2 CL3_Verify_Inductives_NfMemberFree_1
  CL3_Verify_Inductives_NfMemberFree_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem natOpResult_bool_or_lit[local]:
  !c a b e.
    CL_natOpResult c a b = SOME e ==>
    (?n. e = CL_Expr_lit (CL_Literal_natVal n)) \/
    (?bn. e = CL_Expr_const bn [] /\
          (bn = CL_boolTrueName \/ bn = CL_boolFalseName))
Proof
  rpt gen_tac >> simp [CL_natOpResult_def] >>
  rpt (IF_CASES_TAC >> fs []) >> rw [] >> simp []
QED

(* Lean: ConLeche.reduceNat_inv_bool  Verify_Inductives_NfMemberFree.lean:328 *)
Theorem CL_reduceNat_inv_bool:
  !(mode:CL_CheckMode) (env:CL_Env) (fuel:num) (d:num) (e:CL_Expr) (e2:CL_Expr).
    CL_reduceNatFueled mode F env fuel d e = CL_Except_ok (SOME e2) ==>
    (?(n:num). e2 = CL_Expr_lit (CL_Literal_natVal n)) \/
    (?(bn:CL_Name). e2 = CL_Expr_const bn [] /\ (bn = CL_boolTrueName \/ bn = CL_boolFalseName))
Proof
  rpt gen_tac >> simp [CL_reduceNatFueled_def] >>
  Cases_on `e` >> simp [CL_reduceNat_CheckM_def] >>
  rename1 `CL_reduceNat_CheckM _ _ _ (CL_Expr_app f b)` >>
  Cases_on `f` >> simp [CL_reduceNat_CheckM_def] >>
  TRY (rename1 `CL_reduceNat_CheckM _ _ _ (CL_Expr_app (CL_Expr_app f a) b)` >>
       Cases_on `f` >> simp [CL_reduceNat_CheckM_def]) >>
  rename1 `CL_Expr_const c us` >>
  Cases_on `us` >> simp [CL_reduceNat_CheckM_def] >>
  IF_CASES_TAC >> simp [CL_Except_bind_ok, AllCaseEqs()] >>
  rpt strip_tac >> gvs [] >>
  metis_tac [natOpResult_bool_or_lit]
QED
