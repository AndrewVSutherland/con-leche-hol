Theory CL3_Model_Inductives_GenClsSem_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Term_Syntax CLT_Term_Subst CLT_Kernel_Name CLT_Verify_Shift CL_Verify_Subst_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.mkAppN_append'  Model_Inductives_GenClsSem.lean:72 *)
Theorem CL_Model_mkAppN_append':
  !(ass:CL_Expr list) (bs:CL_Expr list) (f:CL_Expr).
    CL_Expr_mkAppN f (ass ++ bs) = CL_Expr_mkAppN (CL_Expr_mkAppN f ass) bs
Proof
  Induct >> simp [CL_Expr_mkAppN_def]
QED

(* Lean: ConLeche.Term.Term.liftN_mkAppN  Model_Inductives_GenClsSem.lean:78 *)
Theorem CL_Term_Term_liftN_mkAppN:
  !(n:num) (k:num) (ass:CL_Term_Term list) (f:CL_Term_Term).
    CL_Term_Term_liftN n (CL_Term_Term_mkAppN f ass) k =
      CL_Term_Term_mkAppN (CL_Term_Term_liftN n f k) (MAP (\(x:CL_Term_Term). CL_Term_Term_liftN n x k) ass)
Proof
  gen_tac >> gen_tac >> Induct >> simp [CL_Term_Term_mkAppN_def, CL_Term_Term_liftN_def]
QED

(* Lean: ConLeche.Model.WScoped.of_erasedEq  Model_Inductives_GenClsSem.lean:86 *)
Theorem CL_Model_WScoped_of_erasedEq:
  !(x:CL_Expr) (x0:CL_Expr) (D:num) (n:num).
    CL_Expr_ErasedEq x x0 ==> CL_Expr_WScoped D x ==> CL_Expr_WScoped n x0 ==> CL_Expr_WScoped n x
Proof
  Induct >> Cases_on `x0` >> simp [CL_Expr_ErasedEq_def, CL_Expr_WScoped_def] >> metis_tac []
QED
