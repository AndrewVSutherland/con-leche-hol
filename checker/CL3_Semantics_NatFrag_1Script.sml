Theory CL3_Semantics_NatFrag_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CL_Verify_Leaves_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Basis_Names
  CLT_Kernel_ExprOps CLT_Kernel_Env CL_Verify_InferLeaves_1 CL_Kernel_Expr_2 CLT3_Kernel_CoreDefs
  CLT_Verify_Shift CLT_Verify_InferLeaves CL3_Verify_NatOpFrag_1 CL3_Verify_NatOpFrag_2 CL3_Verify_NatOpFrag_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.natFrag_subst_syntax  Semantics_NatFrag.lean:29 *)
Theorem CL_Verify_natFrag_subst_syntax:
  !(env:CL_Env) (c:CL_Name) (v:CL_Expr).
    ~CL_Expr_hasFvar v ==>
    CL_Expr_looseBVarsBounded 0 v ==>
    (!(e:CL_Expr).
       CL_Verify_natFragOk env c e ==>
       CL_Expr_WScoped 2 (CL_Expr_substConst0 c v e) /\
       CL_Expr_looseBVarsBounded 0 (CL_Expr_substConst0 c v e) /\
       CL_Expr_LeavesBounded (CL_Expr_substConst0 c v e) /\
       (!(l:num # CL_Expr).
          MEM l (CL_Expr_fvarLeaves (CL_Expr_substConst0 c v e)) ==>
          FST l < 2 /\ SND l = CL_Expr_const CL_natName []))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  `CL_Expr_WScoped 2 v` by metis_tac [CL_Expr_WScoped_of_not_hasFvar] >>
  `CL_Expr_fvarLeaves v = []` by metis_tac [CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
  Induct >> simp [CL_Verify_natFragOk_def, CL_Expr_substConst0_def] >>
  simp [CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
        CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def] >>
  TRY (IF_CASES_TAC >>
       simp [CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
             CL_Expr_fvarLeaves_def]) >>
  rw [CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
      CL_Expr_fvarLeaves_def] >>
  fs [CL_Expr_LeavesBounded_def] >> metis_tac []
QED
