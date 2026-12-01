Theory CL3_Model_Inductives_BlockCtorFuns_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Expr CLT_Kernel_Name CLT_Term_Syntax
  CLT3_Kernel_Env CLT_Kernel_Env CLT_Model_Env_EnvModel CLT_SetTheory_Core CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockCtorPick  Model_Inductives_BlockCtorFuns.lean:26 *)
Datatype:
  CL_Model_BlockCtorPick = <|
    idxArgs : CL_Expr list ;
    ds : (CL_Name -> num) -> CL_Term_Term list ;
    Es : (CL_Name -> num) -> CL_Term_Term list ;
    srcs : num option list ;
    fvsP : CL_Expr list ;
    xFvs : CL_Expr list ;
    xrest : CL_Expr
  |>
End
