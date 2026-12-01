Theory CL3_Model_Inductives_GenRecParams_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CL_Verify_Subst_1 CLT_Kernel_ExprOps
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.erasedEq_mkAppN_args  Model_Inductives_GenRecParams.lean:26 *)
Theorem CL_erasedEq_mkAppN_args:
  !(ass:CL_Expr list) (as':CL_Expr list) (f:CL_Expr) (f':CL_Expr).
    LENGTH as' = LENGTH ass ==>
    CL_Expr_ErasedEq (CL_Expr_mkAppN f' as') (CL_Expr_mkAppN f ass) ==>
    CL_Expr_ErasedEq f' f /\
    (!(j:num) (x:CL_Expr) (x':CL_Expr).
       oEL j ass = SOME x ==> oEL j as' = SOME x' ==> CL_Expr_ErasedEq x' x)
Proof
  Induct_on `ass`
  >- (Cases_on `as'` >> simp [CL_Expr_mkAppN_def, oEL_def]) >>
  Cases_on `as'` >> simp [CL_Expr_mkAppN_def] >>
  rpt gen_tac >>
  rename1 `CL_Expr_ErasedEq (CL_Expr_mkAppN (CL_Expr_app f' a') tail')
                            (CL_Expr_mkAppN (CL_Expr_app f a) tail)` >>
  disch_tac >> disch_tac >>
  first_x_assum (qspecl_then
    [`tail'`, `CL_Expr_app f a`, `CL_Expr_app f' a'`] mp_tac) >>
  simp [CL_Expr_ErasedEq_def] >> strip_tac >> simp [] >>
  gen_tac >> Cases_on `j` >> simp [oEL_def] >> metis_tac []
QED
