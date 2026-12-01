Theory CL3_Model_Inductives_TargetClasses_1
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
  CL3_Verify_Inductives_RecStage_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.tgtClsD  Model_Inductives_TargetClasses.lean:68 *)
Definition CL_Model_tgtClsD_def:
  (CL_Model_tgtClsD : 'V CL_Model_BlockData -> (num -> 'V CL_Model_LfpDatum) -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> 'V CL_Model_LfpDatum)
    (d:'V CL_Model_BlockData)
    (Dc:num -> 'V CL_Model_LfpDatum)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (c:num) =
    if IS_SOME (CL_Model_tgtMajor out c).member then CL_Model_BlockData_toLfp d else Dc c
End

(* Lean: ConLeche.Model.tgtClsψ  Model_Inductives_TargetClasses.lean:73 *)
Definition CL_Model_tgtClspsi_def:
  (CL_Model_tgtClspsi : (num -> CL_ConstantVal) -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_Name -> num) -> num -> CL_Name -> num)
    (cvc:num -> CL_ConstantVal)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (psi:CL_Name -> num)
    (c:num) =
    if IS_SOME (CL_Model_tgtMajor out c).member then
      psi
    else
      CL_Level_substFn psi (cvc c).levelParams (CL_Model_tgtMajor out c).lvls
End

(* Lean: ConLeche.Model.tgtClsM  Model_Inductives_TargetClasses.lean:78 *)
Definition CL_Model_tgtClsM_def:
  (CL_Model_tgtClsM : (num -> num) -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> num)
    (mc:num -> num)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (c:num) =
    if IS_SOME (CL_Model_tgtMajor out c).member then CL_BlockShape_recTgtAt p c else mc c
End

(* Lean: ConLeche.Model.tgtClsFr  Model_Inductives_TargetClasses.lean:82 *)
Definition CL_Model_tgtClsFr_def:
  (CL_Model_tgtClsFr : 'V CL_SetTheory_ops -> 'V CL_Model_BlockData -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_Name -> num) -> (num -> 'V) -> 'V list -> num -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (d:'V CL_Model_BlockData)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (envC:CL_Env)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (c:num) =
    if IS_SOME (CL_Model_tgtMajor out c).member then
      CL_Semantics_consList (TAKE d.nP xs) rho
    else
      CL_Model_keyFrame L (CL_Model_tgtOutDsa acval envC p out psi c) (CL_Model_tgtRP p c)
        (CL_Semantics_consList xs rho)
End

(* Lean: ConLeche.Model.tgtClsG  Model_Inductives_TargetClasses.lean:87 *)
Definition CL_Model_tgtClsG_def:
  (CL_Model_tgtClsG : 'V CL_SetTheory_ops -> 'V CL_Model_BlockData -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_Name -> num) -> (num -> 'V) -> 'V list -> num -> bool)
    (L:'V CL_SetTheory_ops)
    (d:'V CL_Model_BlockData)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (envC:CL_Env)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (c:num) <=>
    if IS_SOME (CL_Model_tgtMajor out c).member then
      CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi) (TAKE d.nP xs) /\
      CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV acval envC p (CL_tgtRs out) psi c) xs
    else
      CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV acval envC p (CL_tgtRs out) psi c) xs
End

(* Lean: ConLeche.Model.tgtClsLive  Model_Inductives_TargetClasses.lean:94 *)
Definition CL_Model_tgtClsLive_def:
  (CL_Model_tgtClsLive : 'V CL_SetTheory_ops -> 'V CL_Model_BlockData -> (num -> 'V CL_Model_LfpDatum) -> (num -> CL_ConstantVal) -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_Name -> num) -> (num -> 'V) -> 'V list -> num -> bool)
    (L:'V CL_SetTheory_ops)
    (d:'V CL_Model_BlockData)
    (Dc:num -> 'V CL_Model_LfpDatum)
    (cvc:num -> CL_ConstantVal)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (envC:CL_Env)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (c:num) <=>
    if IS_SOME (CL_Model_tgtMajor out c).member then
      T
    else
      CL_Model_LfpDatum_FrFit L (CL_Model_tgtClsD d Dc out c) (CL_Model_tgtClspsi cvc out psi c)
        (CL_Model_tgtClsFr L d acval envC p out psi rho xs c)
End
