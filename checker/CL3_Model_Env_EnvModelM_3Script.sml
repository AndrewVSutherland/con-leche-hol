Theory CL3_Model_Env_EnvModelM_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_StructParts CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Name CLT_Kernel_PropWhen CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_Tower_TowerKit
  CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt
  CLT_SetTheory_Derive_TypeU CLT_Term_Syntax CLT_Verify_Denote CLT_Model_Currency CLT_Model_Env_EnvModel
  CLT_Model_Env_Laws CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Kernel_CoreDefs_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Verify_EnvGuards_1 CL3_Model_Env_EnvModel_1 CL3_Model_Env_Laws_1
  CL3_Semantics_EnvFacts_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.NatOpGuardLaw  Model_Env_EnvModelM.lean:452 *)
Definition CL_Model_NatOpGuardLaw_def:
  (CL_Model_NatOpGuardLaw : CL_Env -> bool) (env:CL_Env) <=>
    !(c:CL_Name).
      MEM c CL_natOpNames \/ MEM c CL_natDivModNames ==>
      IS_SOME (CL_Env_findQ env c) ==>
      CL_natOpGuard env c /\ EVERY (CL_natOpPinnedOk env) (CL_natOpDeps c)
End
