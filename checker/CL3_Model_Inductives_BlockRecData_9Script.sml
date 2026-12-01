Theory CL3_Model_Inductives_BlockRecData_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CL_Kernel_ExprOps_1 CLT_Verify_Denote
  CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.readOpenedDoms  Model_Inductives_BlockRecData.lean:1088 *)
Definition CL_Model_readOpenedDoms_def:
  (CL_Model_readOpenedDoms : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> (CL_Name -> num) -> num -> CL_Expr list -> CL_Term_Term list)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (psi:CL_Name -> num)
    _
    [] =
    [] /\
  (CL_Model_readOpenedDoms : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> (CL_Name -> num) -> num -> CL_Expr list -> CL_Term_Term list)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (psi:CL_Name -> num)
    (d:num)
    ((x:CL_Expr) :: (xs:CL_Expr list)) =
    CL_Option_getD (CL_Verify_denote acval env psi d (CL_Expr_fvarTypeD x)) CL_Term_instInhabitedTerm ::
      CL_Model_readOpenedDoms acval env psi (d + 1) xs
End

(* Lean: ConLeche.Model.readOpenedDoms_length_eq  Model_Inductives_BlockRecData.lean:1097 *)
Theorem CL_Model_readOpenedDoms_length_eq:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (psi:CL_Name -> num) (d:num) (fvs:CL_Expr list).
    LENGTH (CL_Model_readOpenedDoms acval env psi d fvs) = LENGTH fvs
Proof
  ntac 3 gen_tac >> Induct_on ‘fvs’ >> simp [CL_Model_readOpenedDoms_def]
QED
