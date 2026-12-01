Theory CL3_Model_Inductives_TargetClasses_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_SetTheory_Core
  CLT_Term_Syntax CLT_Verify_Level CLT3_Kernel_Env CLT_Model_Env_EnvModel CLT_SetTheory_Derive_Empty
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Kernel_Inductives_BlockShape_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_Model_Inductives_TargetOutRows_1
  CL3_Model_Inductives_TargetRuleData_1 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
  CL3_Model_Inductives_BlockRecPreRun_17 CL3_Model_Inductives_TargetIhData_1
  CL3_Model_Inductives_TargetIhData_2 CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2
  CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.tgtClsInj  Model_Inductives_TargetClasses.lean:115 *)
Definition CL_Model_tgtClsInj_def:
  (CL_Model_tgtClsInj : 'V CL_Model_BlockData -> (num -> 'V CL_Model_LfpDatum) -> (num -> num) -> (num -> CL_ConstantVal) -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_Name -> num) -> num -> num -> 'V list -> 'V)
    (d:'V CL_Model_BlockData)
    (Dc:num -> 'V CL_Model_LfpDatum)
    (mc:num -> num)
    (cvc:num -> CL_ConstantVal)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (psi:CL_Name -> num)
    (c:num) =
    (CL_Model_tgtClsD d Dc out c).inj (CL_Model_tgtClspsi cvc out psi c) (CL_Model_tgtClsM mc p out c)
End

(* Lean: ConLeche.Model.tgtClsU  Model_Inductives_TargetClasses.lean:119 *)
Definition CL_Model_tgtClsU_def:
  (CL_Model_tgtClsU : 'V CL_Model_BlockData -> (num -> 'V CL_Model_LfpDatum) -> (num -> num) -> (num -> CL_ConstantVal) -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_Name -> num) -> num -> num)
    (d:'V CL_Model_BlockData)
    (Dc:num -> 'V CL_Model_LfpDatum)
    (mc:num -> num)
    (cvc:num -> CL_ConstantVal)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (psi:CL_Name -> num)
    (c:num) =
    (CL_Model_tgtClsD d Dc out c).u (CL_Model_tgtClsM mc p out c) (CL_Model_tgtClspsi cvc out psi c)
End

(* Lean: ConLeche.Model.tgtClsNIdx  Model_Inductives_TargetClasses.lean:123 *)
Definition CL_Model_tgtClsNIdx_def:
  (CL_Model_tgtClsNIdx : 'V CL_Model_BlockData -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> num)
    (d:'V CL_Model_BlockData)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (c:num) =
    if IS_SOME (CL_Model_tgtMajor out c).member then
      CL_Model_BlockData_nIdxAt d (CL_BlockShape_recTgtAt p c)
    else
      (CL_Model_tgtMajor out c).nIdx
End

(* Lean: ConLeche.Model.tgtClsTup  Model_Inductives_TargetClasses.lean:127 *)
Definition CL_Model_tgtClsTup_def:
  (CL_Model_tgtClsTup : 'V CL_SetTheory_ops -> 'V CL_Model_BlockData -> (num -> 'V CL_Model_LfpDatum) -> (num -> num) -> (num -> CL_ConstantVal) -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_Name -> num) -> num -> 'V list -> 'V)
    (L:'V CL_SetTheory_ops)
    (d:'V CL_Model_BlockData)
    (Dc:num -> 'V CL_Model_LfpDatum)
    (mc:num -> num)
    (cvc:num -> CL_ConstantVal)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (psi:CL_Name -> num)
    (c:num)
    (is:'V list) =
    CL_Semantics_tupW L (CL_Model_tgtClsU d Dc mc cvc p out psi c) is
End
