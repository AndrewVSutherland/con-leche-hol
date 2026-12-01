Theory CL3_Model_Inductives_ContSem_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Env CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_ContSem_1 CL3_Model_Inductives_ContSem_2
  CL3_Model_Inductives_ContSem_3 CL3_Model_Inductives_ContSem_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem leaves_mkAppN_head_aux[local]:
  !l xs f. MEM l (CL_Expr_fvarLeaves f) ==>
           MEM l (CL_Expr_fvarLeaves (CL_Expr_mkAppN f xs))
Proof
  Induct_on `xs` >> simp [CL_Expr_mkAppN_def] >>
  metis_tac [CL_Expr_fvarLeaves_def, MEM_APPEND]
QED

(* Lean: ConLeche.Model.leaves_mkAppN_arg  Model_Inductives_ContSem.lean:137 *)
Theorem CL_Model_leaves_mkAppN_arg:
  !(l:num # CL_Expr) (xs:CL_Expr list) (f:CL_Expr) (x:CL_Expr).
    MEM x xs ==> MEM l (CL_Expr_fvarLeaves x) ==> MEM l (CL_Expr_fvarLeaves (CL_Expr_mkAppN f xs))
Proof
  Induct_on `xs` >> simp [CL_Expr_mkAppN_def] >>
  metis_tac [leaves_mkAppN_head_aux, CL_Expr_fvarLeaves_def, MEM_APPEND]
QED

(* Lean: ConLeche.Model.leaves_mkAppN_arg.leaves_mkAppN_head  Model_Inductives_ContSem.lean:147 *)
Theorem CL_Model_leaves_mkAppN_arg_leaves_mkAppN_head:
  !(l:num # CL_Expr) (xs:CL_Expr list) (f:CL_Expr).
    MEM l (CL_Expr_fvarLeaves f) ==> MEM l (CL_Expr_fvarLeaves (CL_Expr_mkAppN f xs))
Proof
  ACCEPT_TAC leaves_mkAppN_head_aux
QED

(* Lean: ConLeche.Model.nestContainer_find  Model_Inductives_ContSem.lean:154 *)
Theorem CL_Model_nestContainer_find:
  !(ctx:CL_NestCtx) (CC:CL_Name) (q:num # (CL_ConstantVal # num) list).
    CL_nestContainer ctx CC = SOME q ==>
    (?(cv:CL_ConstantVal) (caps:CL_IndCaps). ctx.findQ CC = SOME (CL_ConstantInfo_indInfo cv caps))
Proof
  rpt gen_tac >> Cases_on `ctx.findQ CC` >> simp [CL_nestContainer_def] >>
  Cases_on `x` >> simp []
QED
