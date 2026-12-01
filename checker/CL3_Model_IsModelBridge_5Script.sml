Theory CL3_Model_IsModelBridge_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_IsModel CLT3_Kernel_Inductives_IotaRead
  CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name
  CLT_SetModel_Ops CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Univ CLT_Verify_Level CLT3_Kernel_Basis CLT3_Kernel_Env
  CLT3_Kernel_Inductives_IotaEq CLT_Kernel_ExprOps CLT_Model_Env_EnvModel CLT_Term_Syntax CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Denotes_1 CL3_Model_RuleEqsSound_1
  CL3_Model_RuleEqsSound_2 CL3_Model_RuleEqsSound_3 CL3_Model_RuleEqsSound_4 CL3_Model_RuleEqsSound_5
  CL3_Model_RuleEqsSound_6 CL3_Verify_Resolves_1 CL3_Verify_Resolves_2 CL3_Verify_Resolves_3
  CL3_Kernel_Inductives_IotaRead_1 CL3_Model_Denotes_1 CL3_Model_Denotes_2 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_IsModelRecords_1
  CL3_Verify_IsModelRecords_2 CL3_Verify_IsModelRecords_3 CL3_Model_IsModelBridge_1 CL3_Model_IsModelBridge_2
  CL3_Model_IsModelBridge_3 CL3_Model_IsModelBridge_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.EqReads  Model_IsModelBridge.lean:297 *)
Definition CL_EqReads_def:
  (CL_EqReads : 'V CL_SetTheory_ops -> (CL_Name -> num list -> 'V) -> bool) (L:'V CL_SetTheory_ops)
    (model:CL_Name -> num list -> 'V) <=>
    !(k:num) (TT:'V) (L1:'V) (R:'V).
      L.Mem TT (CL_SetTheory_univ L k) ==>
      L.Mem L1 TT ==>
      L.Mem R TT ==>
      CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L (model CL_eqName [k]) TT) L1) R =
        CL_SetTheory_eqv L L1 R
End
