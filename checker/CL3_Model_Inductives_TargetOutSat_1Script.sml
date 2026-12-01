Theory CL3_Model_Inductives_TargetOutSat_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Verify_Shift
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.wscoped_of_getAppArgs  Model_Inductives_TargetOutSat.lean:65 *)
Theorem CL_Model_wscoped_of_getAppArgs:
  !(e:CL_Expr) (d:num).
    CL_Expr_WScoped d e ==> (!(x:CL_Expr). MEM x (CL_Expr_getAppArgs e) ==> CL_Expr_WScoped d x)
Proof
  Induct >> simp [CL_Expr_getAppArgs_def, CL_Expr_WScoped_def, MEM_APPEND] >>
  metis_tac []
QED
