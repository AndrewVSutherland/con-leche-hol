Theory CL3_Model_BasisLfp_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_StructParts CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Kernel_PropWhen CLT_Semantics_Interp
  CLT_Semantics_Tower_TowerKit CLT_SetModel_TupleTower CLT_SetTheory_Core CLT_SetTheory_Derive_Empty
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_Omega CLT_SetTheory_Derive_Pt
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Univ CLT_Term_Syntax CLT_Verify_Denote CLT_SetModel_Value
  CLT_SetTheory_Derive_Tg CLT_SetTheory_Derive_TypeU CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL3_Kernel_Inductives_Positivity_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_BasisLfp_1 CL3_Model_BasisLfp_2
  CL3_Model_BasisLfp_3 CL3_Model_BasisLfp_4 CL3_Model_BasisLfp_5 CL3_Model_BasisLfp_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.emptyLfp  Model_BasisLfp.lean:222 *)
Definition CL_Model_emptyLfp_def:
  (CL_Model_emptyLfp : 'V CL_SetTheory_ops -> CL_Name -> num -> 'V CL_Model_LfpDatum)
    (L:'V CL_SetTheory_ops)
    (nm:CL_Name)
    (w:num) =
    CL_Model_lfp0 L nm (\(x:CL_Name -> num). w) (\(x:'V). CL_SetTheory_empty L)
      (\(x:num) (x1:'V list). CL_SetTheory_unitAt L w)
      0
      (\(x:num). nm)
      (\(x:num). [])
End
