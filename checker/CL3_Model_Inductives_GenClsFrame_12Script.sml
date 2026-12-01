Theory CL3_Model_Inductives_GenClsFrame_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CL_Verify_Subst_1 CL3_Model_Reading_LpDefF_1 CL3_Model_Reading_LpDefF_2
  CL3_Model_Inductives_GenClsFrame_1 CL3_Model_Inductives_GenClsFrame_2 CL3_Model_Inductives_GenClsFrame_3
  CL3_Model_Inductives_GenClsFrame_7 CL3_Model_Inductives_GenClsFrame_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.lpDefF_of_erasedEq  Model_Inductives_GenClsFrame.lean:1295 *)
Theorem CL_Model_lpDefF_of_erasedEq:
  !(ps:CL_Name list) (a:CL_Expr) (b:CL_Expr).
    CL_Expr_ErasedEq a b ==> CL_Model_lpDefF ps b ==> CL_Model_lpDefF ps a
Proof
  gen_tac >> Induct_on `a` >> Cases_on `b` >>
  simp [CL_Expr_ErasedEq_def, CL_Model_lpDefF_def] >>
  rw [] >> metis_tac []
QED
