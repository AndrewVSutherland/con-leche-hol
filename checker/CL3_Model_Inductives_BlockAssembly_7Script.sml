Theory CL3_Model_Inductives_BlockAssembly_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax
  CLT3_Kernel_CoreDefs CLT3_Kernel_Env CLT3_Kernel_Inductives_BlockInstall CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_ExprOps CLT_Semantics_Sat CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2 CL3_Model_Inductives_FormerInEnv_1
  CL3_Model_Inductives_FormerInEnv_2 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Verify_Inductives_BlockInv_1
  CL3_Verify_Inductives_BlockInv_2 CL3_Verify_Inductives_BlockInv_4 CL3_Verify_Inductives_DirectInv_1
  CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3 CL3_Model_Inductives_BlockAssembly_1
  CL3_Model_Inductives_BlockAssembly_3 CL3_Model_Inductives_BlockAssembly_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockMemberPick  Model_Inductives_BlockAssembly.lean:621 *)
Datatype:
  CL_Model_BlockMemberPick = <|
    idxF : num -> CL_Expr list ;
    dsF : num -> (CL_Name -> num) -> CL_Term_Term list ;
    esF : num -> (CL_Name -> num) -> CL_Term_Term list ;
    srcsF : num -> num option list ;
    fvsPF : num -> CL_Expr list ;
    xFvsF : num -> CL_Expr list ;
    xrestF : num -> CL_Expr ;
    absF : num -> (CL_Name -> num) -> CL_Term_Term list ;
    nf : num -> CL_Expr
  |>
End
