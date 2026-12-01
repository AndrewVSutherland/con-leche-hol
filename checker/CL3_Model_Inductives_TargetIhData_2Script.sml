Theory CL3_Model_Inductives_TargetIhData_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name
  CLT_Term_Syntax CLT_Verify_Denote CLT_SetTheory_Core CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRecData_16
  CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_TargetIhData_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockHoleFitRel  Model_Inductives_TargetIhData.lean:75 *)
Definition CL_Model_blockHoleFitRel_def:
  (CL_Model_blockHoleFitRel : 'V CL_SetTheory_ops -> 'V CL_Model_BlockData -> (CL_Name -> num) -> (num -> 'V) -> (num -> num) -> 'V list -> num -> 'V -> num -> 'V list -> bool)
    (L:'V CL_SetTheory_ops)
    (d:'V CL_Model_BlockData)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (mem:num -> num)
    (xs:'V list)
    (c:num)
    (i:'V)
    (j:num)
    (fs:'V list) <=>
    CL_Model_LfpDatum_HFits L (CL_Model_BlockData_toLfp d) psi (CL_Semantics_consList (TAKE d.nP xs) rho)
      (CL_Model_LfpDatum_carrier L (CL_Model_BlockData_toLfp d) psi
         (CL_Semantics_consList (TAKE d.nP xs) rho))
      i
      (mem c)
      j
      fs
End
