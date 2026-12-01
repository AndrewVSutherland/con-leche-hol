Theory CL3_Verify_Leaves_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Verify_Shift
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name CL_Verify_Shift_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.fvarLeaves_abstract1_lt  Verify_Leaves.lean:148 *)
Theorem CL_Expr_fvarLeaves_abstract1_lt:
  !(D:num) (e:CL_Expr) (k:num).
    CL_Expr_WScoped (D + 1) e ==>
    (!(l:num # CL_Expr).
       MEM l (CL_Expr_fvarLeaves (CL_Expr_abstract1 e D k)) ==> MEM l (CL_Expr_fvarLeaves e) /\ FST l < D)
Proof
  gen_tac >> Induct_on `e` >>
  simp [CL_Expr_WScoped_def, CL_Expr_abstract1_def,
        CL_Expr_fvarLeaves_def, MEM_APPEND] >>
  TRY (metis_tac []) >>
  rpt gen_tac >> strip_tac >> Cases_on `n = D` >>
  gvs [CL_Expr_fvarLeaves_def] >>
  `n < D` by decide_tac >>
  rpt strip_tac >> gvs [] >>
  metis_tac [CL_Expr_fvarLeaves_lt_of_wscoped, LESS_TRANS]
QED
