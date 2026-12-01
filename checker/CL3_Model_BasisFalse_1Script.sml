Theory CL3_Model_BasisFalse_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CL_Verify_Denote_1 CLT_Kernel_Level CLT_Verify_EnvPreds
  CLT_Verify_Denote CL3_Semantics_BasisType_1 CLT_Kernel_Basis_False
  CLT_Kernel_Basis_Builder CLT_Term_Const CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denote_falseA_type  Model_BasisFalse.lean:45 *)
Theorem CL_Model_denote_falseA_type:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num).
    CL_Verify_denote acval <| consts := (CL_falseI :: env.consts) ; tables := env.tables |> psi 0
      (CL_ConstantInfo_toConstantVal CL_falseI).type =
      SOME (CL_Semantics_BConst_typeAV CL_Term_BConst_empty [0])
Proof
  simp [CL_falseI_def, CL_falseA_def, CL_ConstantInfo_toConstantVal_def,
        CL_BasisDSL_prop_def, CL_Verify_denote_sort, CL_Level_eval_def,
        CL_Semantics_BConst_typeAV_def, CL_Term_lv_def, CL_List_getD_def,
        CL_Option_getD_def, oEL_def]
QED
