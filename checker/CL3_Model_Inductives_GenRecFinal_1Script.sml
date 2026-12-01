Theory CL3_Model_Inductives_GenRecFinal_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_StructParts CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Expr CLT_SetTheory_Derive_Pt CLT_Verify_Denote_VClosed
  CLT_Kernel_Name CLT3_Kernel_Inductives_GenRec CLT_Verify_Inductives_NestedRead CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT_Semantics_WellDenoted CLT3_Kernel_Inductives_RecCheck CLT_Kernel_ExprOps CLT_Kernel_CoreDefs
  CLT3_Kernel_Inductives_BlockInstall CLT_Kernel_Level CLT_Semantics_Sat CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CLT_SetModel_TupleTower CLT_Verify_EnvWF CLT_Model_Currency
  CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CL3_Model_Inductives_GenClsFrame_1
  CL3_Model_Inductives_GenClsFrame_2 CL3_Model_Inductives_GenClsFrame_3 CL3_Model_Inductives_GenClsFrame_4
  CL3_Model_Inductives_GenClsFrame_5 CL3_Model_Inductives_GenClsFrame_6 CL3_Model_Inductives_GenClsFrame_7
  CL3_Model_Inductives_GenClsFrame_8 CL3_Model_Inductives_GenClsFrame_9 CL3_Model_Inductives_GenClsFrame_10
  CL3_Model_Inductives_GenClsFrame_11 CL3_Model_Inductives_GenClsFrame_12 CL3_Model_Inductives_GenClsFrame_13
  CL3_Model_Inductives_GenClsFrame_14 CL3_Model_Inductives_ClassGenMinor_1 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_12
  CL3_Model_Inductives_BlockRecData_13 CL3_Model_Inductives_BlockRecData_14
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRecData_16
  CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_BlockRecData_18 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_TargetOutRows_1
  CL3_Model_Inductives_TargetOutRows_2 CL3_Model_Inductives_GenClsRows_1 CL3_Model_Inductives_GenClsRows_2
  CL3_Model_Inductives_GenClsRows_3 CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2
  CL3_Model_Inductives_GenClsSem_1 CL3_Model_Inductives_GenClsSem_2 CL3_Model_Inductives_GenClsSem_3
  CL3_Model_Inductives_GenClsSem_4 CL3_Model_Inductives_GenClsSem_5 CL3_Model_Inductives_GenClsSem_6
  CL3_Model_Inductives_GenClsSem_7 CL3_Model_Inductives_GenClsSem_8 CL3_Model_Inductives_GenClsSem_9
  CL3_Model_Inductives_GenClsSem_10 CL3_Model_Inductives_GenClsSem_11 CL3_Model_Inductives_GenClsSem_12
  CL3_Model_Inductives_BlockDeclRun_1 CL3_Model_Inductives_BlockDeclRun_2 CL3_Model_Inductives_BlockDeclRun_3
  CL3_Model_Inductives_BlockDeclRun_4 CL3_Model_Inductives_GenClsRhs_1 CL3_Model_Inductives_GenClsRhs_2
  CL3_Model_Inductives_GenClsRhs_3 CL3_Model_Inductives_GenClsRhs_4 CL3_Model_Inductives_GenClsRhs_5
  CL3_Model_Inductives_GenClsRhs_6 CL3_Model_Inductives_GenClsRhs_7 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_FamilyRun_1
  CL3_Model_Inductives_FamilyRun_2 CL3_Model_Inductives_ClassRecKit_1 CL3_Model_Inductives_ClassRecKit_2
  CL3_Model_Inductives_ClassRecKit_3 CL3_Model_Inductives_ClassRecKit_4 CL3_Model_Inductives_ClassRecKit_5
  CL3_Model_Inductives_GenRecAssembly_1 CL3_Model_Inductives_GenRecAssembly_2 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_GenRecFit1_1 CL3_Model_Inductives_GenRecFit1_2
  CL3_Model_Inductives_GenRecFit1_3 CL3_Model_Inductives_GenRecFit1_4 CL3_Model_Inductives_GenRecFit1_5
  CL3_Model_Inductives_GenRecFit1_6 CL3_Verify_Inductives_NestNfScope_1 CL3_Verify_Inductives_NestNfScope_2
  CL3_Verify_Inductives_NestNfScope_3 CL3_Verify_Inductives_NestNfScope_4 CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Inductives_TargetIhData_1 CL3_Model_Inductives_TargetIhData_2
  CL3_Model_Inductives_GenRecExtra_1 CL3_Model_Inductives_GenRecExtra_2 CL3_Model_Inductives_GenRecExtra_3
  CL3_Model_Inductives_GenRecExtra_4 CL3_Model_Inductives_GenRecExtra_5 CL3_Model_Inductives_GenRecExtra_6
  CL3_Model_Inductives_GenRecExtra_7 CL3_Model_Inductives_GenRecExtra_8 CL3_Model_Inductives_GenRecExtra_9
  CL3_Model_Inductives_GenRecExtra_10 CL3_Model_Inductives_GenRecExtra_11 CL3_Model_Inductives_GenRecExtra_12
  CL3_Model_Inductives_GenRecExtra_13 CL3_Model_Inductives_GenRecExtra_14 CL3_Model_Inductives_GenRecExtra_15
  CL3_Model_Inductives_GenRecExtra_16 CL3_Model_Inductives_GenRecExtra_17 CL3_Model_Inductives_GenRecExtra_18
  CL3_Model_Inductives_GenRecExtra_19 CL3_Model_Inductives_GenRecExtra_20 CL3_Model_Inductives_GenRecExtra_21
  CL3_Model_Inductives_GenRecExtra_22 CL3_Model_Inductives_GenRecExtra_23 CL3_Model_Inductives_GenRecExtra_24
  CL3_Model_Inductives_GenRecExtra_25 CL3_Model_Inductives_GenRecExtra_26 CL3_Model_Inductives_DeclBlock_1
  CL3_Model_Inductives_DeclBlock_2 CL3_Model_Inductives_DeclBlock_3 CL3_Model_Inductives_DeclBlock_4
  CL3_Model_Inductives_DeclBlock_5 CL3_Model_Inductives_NestedRecRest_1 CL3_Model_Inductives_NestedRecRest_2
  CL3_Model_Inductives_NestedRecRest_3 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_Model_Inductives_BlockRecMem_1
  CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4
  CL3_Model_Inductives_GenRecRules_1 CL3_Model_Inductives_GenRecRules_2 CL3_Model_Inductives_GenRecRules_3
  CL3_Model_Inductives_GenRecRules_4 CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_6
  CL3_Model_Inductives_GenRecRules_7 CL3_Model_Inductives_GenRecRules_8 CL3_Model_Inductives_GenRecRules_9
  CL3_Model_Inductives_GenRecRules_10 CL3_Model_Inductives_GenRecRules_11 CL3_Model_Inductives_GenRecRules_12
  CL3_Model_Inductives_GenRecRules_13 CL3_Model_Inductives_GenRecRules_14 CL3_Model_Inductives_GenRecRules_15
  CL3_Model_Inductives_GenRecRules_16 CL3_Model_Inductives_GenRecRules_17 CL3_Model_Inductives_GenRecRules_18
  CL3_Model_Inductives_GenRecRules_19 CL3_Model_Inductives_GenRecRules_20 CL3_Model_Inductives_GenRecRules_21
  CL3_Model_Inductives_GenRecRules_22 CL3_Model_Inductives_GenRecRules_23 CL3_Model_Inductives_GenRecRules_24
  CL3_Model_Inductives_GenRecRules_25 CL3_Model_Inductives_GenRecRules_26 CL3_Model_Inductives_GenRecRules_27
  CL3_Model_Inductives_GenRecRules_28 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Model_Inductives_BlockRecAssembly_1 CL3_Model_Inductives_BlockRecAssembly_2
  CL3_Model_Inductives_BlockRecAssembly_3 CL3_Model_Inductives_BlockRecAssembly_4
  CL3_Model_Inductives_BlockRecAssembly_5 CL3_Model_Inductives_BlockRecAssembly_6
  CL3_Model_Inductives_BlockRecAssembly_7 CL3_Model_Inductives_GenRecClasses_1
  CL3_Model_Inductives_GenRecClasses_2 CL3_Model_Inductives_GenRecClasses_3
  CL3_Model_Inductives_GenRecClasses_4 CL3_Model_Inductives_BlockStageCtors_1
  CL3_Model_Inductives_BlockStageCtors_2 CL3_Model_Inductives_BlockStageCtors_3
  CL3_Model_Inductives_BlockStageCtors_4 CL3_Model_Inductives_GenRecFit2_1 CL3_Model_Inductives_GenRecFit2_2
  CL3_Model_Inductives_GenRecFit2_3 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4
  CL3_Model_Cover_5 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Model_Inductives_BlockDatum_1
  CL3_Model_Inductives_BlockDatum_2 CL3_Model_Inductives_BlockDatum_3 CL3_Model_Inductives_BlockDatum_4
  CL3_Model_Inductives_BlockDatum_5 CL3_Model_Inductives_TargetClass_1 CL3_Model_Inductives_TargetClass_2
  CL3_Verify_Inductives_GenRecScoped_1 CL3_Verify_Inductives_GenRecScoped_2
  CL3_Verify_Inductives_GenRecScoped_3 CL3_Verify_Inductives_GenRecScoped_4
  CL3_Verify_Inductives_GenRecScoped_5 CL3_Model_Inductives_GenRecStage_1 CL3_Model_Inductives_GenRecStage_2
  CL3_Model_Inductives_GenRecStage_3 CL3_Model_Inductives_BlockAssembly_1 CL3_Model_Inductives_BlockAssembly_2
  CL3_Model_Inductives_BlockAssembly_3 CL3_Model_Inductives_BlockAssembly_4
  CL3_Model_Inductives_BlockAssembly_5 CL3_Model_Inductives_BlockAssembly_6
  CL3_Model_Inductives_BlockAssembly_7 CL3_Model_Inductives_BlockAssembly_8
  CL3_Model_Inductives_BlockAssembly_9 CL3_Model_Inductives_GenClsCall_1 CL3_Model_Inductives_GenClsCall_2
  CL3_Model_Inductives_GenClsCall_3 CL3_Model_Inductives_GenClsCall_4 CL3_Model_Inductives_GenClsData_1
  CL3_Model_Inductives_GenClsData_2 CL3_Model_Inductives_GenClsData_3 CL3_Model_Inductives_GenClsData_4
  CL3_Model_Inductives_GenClsData_5 CL3_Model_Inductives_GenClsData_6 CL3_Model_Inductives_GenRecPre_1
  CL3_Model_Inductives_GenRecPre_2 CL3_Model_Inductives_GenRecPre_3 CL3_Model_Inductives_GenRecPre_4
  CL3_Model_Inductives_GenRecPre_5 CL3_Model_Inductives_GenRecPre_6 CL3_Model_Inductives_GenRecPre_7
  CL3_Model_Inductives_GenRecPre_8 CL3_Model_Inductives_GenRecPre_9 CL3_Model_Inductives_GenRecPre_10
  CL3_Model_Inductives_GenRecPre_11 CL3_Model_Inductives_GenRecPre_12 CL3_Model_Inductives_GenRecPre_13
  CL3_Model_Inductives_GenRecPre_14 CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2
  CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5
  CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8
  CL3_Model_Inductives_ClassGenStep_1 CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2
  CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4 CL3_Model_Inductives_GenRecPins_1
  CL3_Model_Inductives_GenRecPins_2 CL3_Model_Inductives_GenRecPins_3 CL3_Model_Inductives_GenRecPins_4
  CL3_Model_Inductives_BlockRecPreHpre_1 CL3_Model_Inductives_BlockRecPreHpre_2
  CL3_Model_Inductives_BlockRecPreHpre_3 CL3_Model_Inductives_BlockPosRun_1 CL3_Model_Inductives_BlockPosRun_2
  CL3_Model_Inductives_BlockPosRun_3 CL3_Model_Inductives_BlockPosRun_4 CL3_Model_Inductives_BlockPosRun_5
  CL3_Model_Inductives_BlockPosRun_6 CL3_Model_Inductives_BlockPosRun_7 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockAbsRead_1
  CL3_Verify_Inductives_TargetAuxFire_1 CL3_Verify_Inductives_TargetAuxFire_2
  CL3_Verify_Inductives_TargetAuxFire_3 CL3_Verify_Inductives_TargetAuxFire_4
  CL3_Verify_Inductives_TargetAuxFire_5 CL3_Verify_Inductives_TargetAuxFire_6
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3
  CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6
  CL3_Kernel_Inductives_BlockTail_1 CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10
  CL3_Model_Inductives_GenRecPreRun_1 CL3_Model_Inductives_GenRecPreRun_2 CL3_Model_Inductives_GenRecPreRun_3
  CL3_Model_Inductives_GenRecPreRun_4 CL3_Model_Inductives_GenRecPreRun_5 CL3_Model_Inductives_GenRecPreRun_6
  CL3_Model_Inductives_GenRecPreRun_7 CL3_Model_Inductives_GenRecPreRun_8 CL3_Model_Inductives_GenRecPreRun_9
  CL3_Model_Inductives_GenRecPreRun_10 CL3_Model_Inductives_GenRecFit_1 CL3_Model_Inductives_GenRecFit_2
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
  CL3_Model_Inductives_BlockRecPreRun_17 CL3_Model_Inductives_BlockRecLaw_1 CL3_Model_Inductives_BlockRecLaw_2
  CL3_Model_Inductives_BlockRecLaw_3 CL3_Model_Inductives_BlockRecLaw_4 CL3_Model_Inductives_BlockRecLaw_5
  CL3_Model_Inductives_BlockRecLaw_6 CL3_Model_Inductives_BlockRecLaw_7 CL3_Model_Inductives_BlockRecLaw_8
  CL3_Model_Inductives_BlockRecLaw_9 CL3_Model_Inductives_BlockRecLaw_10 CL3_Kernel_CheckerBase_1
  CL3_Model_Env_LfpHoleOp_1 CL3_Model_Env_LfpHoleOp_2 CL3_Model_Env_LfpHoleOp_3 CL3_Model_Env_LfpHoleOp_4
  CL3_Kernel_Inductives_BlockInstall_1 CL3_SetModel_TaggedSum_1 CL3_Model_Inductives_BlockData_1
  CL3_Model_Inductives_BlockData_2 CL3_Verify_Inductives_PositivityInv_1 CL3_Verify_Inductives_PositivityInv_2
  CL3_Verify_Inductives_PositivityInv_3 CL3_Model_Inductives_GenClsMinor_1 CL3_Model_Inductives_GenClsMinor_2
  CL3_Model_Inductives_GenClsMinor_3 CL3_Model_Inductives_GenClsMinor_4 CL3_Model_Inductives_GenClsMinor_5
  CL3_Model_Inductives_GenClsMinor_6 CL3_Model_Inductives_GenClassNodes_1 CL3_Model_Inductives_GenClassNodes_2
  CL3_Model_Inductives_GenClassNodes_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem genRecFinal_tgtMajor:
  CL_Model_tgtMajor = CL_tgtMajorsOf
Proof
  simp[CL_Model_tgtMajor_def, CL_tgtMajorsOf_def, FUN_EQ_THM]
QED

Theorem genRecFinal_tgtK[simp]:
  FST (CL_tgtRulesR pp Ms j r) = CL_recKExpected pp (Ms j)
Proof
  simp[CL_tgtRulesR_def]
QED

Theorem genRecFinal_find_mem:
  !xs P x. FIND P xs = SOME x ==> MEM x xs
Proof
  Induct >> simp[FIND_thm] >> rw[FIND_thm] >> gvs[] >> metis_tac[]
QED

Theorem genRecFinal_core_closed:
  !L env m d pp isRec A.
    CL_EnvWF env ==>
    CL_Model_BlockNamesOk d (CL_BlockShape_formers pp) ==>
    CL_Model_BlockCtorsCore L env m d (CL_BlockShape_lps pp)
      (CL_BlockShape_formers pp) pp isRec A d.k ==>
    (!c. c < LENGTH (CL_BlockShape_memberCtors pp) ==>
      oEL c (CL_BlockShape_memberCtors pp) = SOME (d.ctorsM c)) ==>
    (!cv. MEM cv (CL_BlockShape_formers pp) ==> CL_ScB 0 cv.type) /\
    (!ms. MEM ms pp.members ==> ~CL_Expr_hasFvar ms.cvT.type) /\
    (!cs. MEM cs (CL_BlockShape_memberCtors pp) ==>
      !c. MEM c cs ==> CL_ScB 0 (FST c).type)
Proof
  rpt gen_tac >> rpt strip_tac >>
  `!cv. MEM cv (CL_BlockShape_formers pp) ==> CL_ScB 0 cv.type` by (
   rpt strip_tac >> qpat_x_assum `MEM cv0 _` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >> rpt BasicProvers.VAR_EQ_TAC >> fs[CL_Model_BlockCtorsCore_def] >>
   first_x_assum (qspecl_then [`n`, `EL n (CL_BlockShape_formers pp)`] mp_tac) >>
   simp[oEL_THM] >> strip_tac >> fs[CL_Model_FormerInEnv_def, CL_Model_FormerDeclared_def] >>
   metis_tac[CL_ScB_of_closed])
  >- (first_assum irule >> simp[])
  >- (`MEM ms.cvT (CL_BlockShape_formers pp)` by (simp[CL_BlockShape_formers_def, MEM_MAP] >> metis_tac[]) >>
      metis_tac[CL_ScB_closed])
  >- (rpt strip_tac >> qpat_x_assum `MEM cs _` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >> rpt BasicProvers.VAR_EQ_TAC >>
   qpat_x_assum `MEM c _` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >> rpt BasicProvers.VAR_EQ_TAC >>
   first_x_assum (qspec_then `n` mp_tac) >> simp[oEL_THM] >> strip_tac >>
   `n' < LENGTH (d.ctorsM n)` by metis_tac[] >>
   `n < d.k` by (fs[CL_Model_BlockNamesOk_def] >> metis_tac[oEL_THM]) >>
   fs[CL_Model_BlockCtorsCore_def] >>
   qpat_x_assum `!c. c < d.k ==> _` (qspec_then `n` mp_tac) >> simp[] >>
   disch_then (qspecl_then [`n'`,`EL n' (d.ctorsM n)`] mp_tac) >> simp[oEL_THM] >> strip_tac >>
   fs[CL_Env_findQ_def] >> imp_res_tac genRecFinal_find_mem >> fs[CL_EnvWF_def] >> res_tac >> fs[CL_ConstWF_def] >>
   fs[CL_ConstantInfo_toConstantVal_def] >> metis_tac[CL_ScB_of_closed])
QED

Theorem genRecFinal_tgtRP:
  CL_Model_tgtRP = CL_BlockShape_rulePrefixAt
Proof
  simp[FUN_EQ_THM, CL_Model_tgtRP_def, CL_BlockShape_rulePrefixAt_def]
QED

(* proof of genRecStage: a goalstack replay; helper tactics below are local to this theorem *)
val goal_tm = ``  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (block:CL_ConstantInfo list) (envC:CL_Env) (envI:CL_Env) (pp:CL_BlockShape)
      (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
      (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
      (dR:'V CL_Model_BlockData) (isRecR:bool)
      (A:num -> (CL_Name -> num) -> CL_Term_Term)
      (kindsR:CL_NestFieldKind list list list) (nfsR:CL_Expr list list) (posR:CL_NestState).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_Model_GenRecCtx L FF block envC envI pp out mpC dR isRecR A kindsR nfsR posR ==>
       (!(rc:CL_RecShape). MEM rc pp.recs ==> ~MEM rc.cvR.name CL_reservedBasisNames) ==>
       CL_Model_BlockRecStagedT L envC pp out mpC)``;
val top_goal = proofManagerLib.top_goal;
val drop = proofManagerLib.drop;
fun asmsn n = let val (a,_) = top_goal() in List.app (fn t => let val s = term_to_string t in print ("* "^String.substring(s,0,Int.min(400,String.size s))^"\n") end) (List.take(a, Int.min(n,length a))) end;
fun ee t = (proofManagerLib.expandf t; ());
fun concl1 () = let val (_,w) = top_goal() val s = term_to_string w in print ("GOAL: "^String.substring(s,0,Int.min(1500,String.size s))^"\n") end;
fun showg n = let val (a,w) = top_goal() val k = length a val _ = print ("NASM "^Int.toString k^"\n") in print ("GOAL: "^term_to_string w^"\n"); asmsn n end;

val g = proofManagerLib.g;
val _ = (drop(); ()) handle _ => ();
g `^goal_tm`;
ee (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >> strip_tac);
ee (qpat_x_assum `CL_Model_GenRecCtx _ _ _ _ _ _ _ _ _ _ _ _ _ _` (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [CL_Model_GenRecCtx_def] th)));
fun end_tup l = case l of [x] => x | x::r => pairSyntax.mk_pair(x, end_tup r);
val Rtup = let val (a,w) = top_goal()
  val vs = free_varsl (w::a)
  fun v n = valOf (List.find (fn x => #1 (dest_var x) = n) vs)
  val l = map v ["cvRis","rd","ctx","holes","keys","Ms0","st","Ms","ctors","formerTysC","pre","cvGs"]
  in end_tup l end;
val Rty = type_of Rtup;
val insts = ref ([]:(string*term) list);
fun fixR th =
  let val vs = free_vars (concl th)
      val rv = List.filter (fn v => #1 (dest_var v) = "R" andalso (can (match_type Rty) (type_of v)) ) vs
      val th1 = case rv of [] => th | v::_ => INST [v |-> Rtup] th
      val th2 = List.foldl (fn ((n,t),th) => (case List.find (fn v => #1 (dest_var v) = n) (free_vars (concl th)) of SOME v => INST [v |-> t] th | NONE => th)) th1 (!insts)
  in REWRITE_RULE [pairTheory.FST, pairTheory.SND] th2 end;
fun split_conj_ant th =
  let val c = concl th in
    if is_imp_only c andalso is_conj (fst (dest_imp c))
    then CONV_RULE (REWR_CONV (GSYM AND_IMP_INTRO)) th else th end;
fun chain asl th =
  let val th = split_conj_ant (SPEC_ALL (fixR th)) in
    if is_imp_only (concl th) then
      let val ant = fst (dest_imp (concl th))
          fun try [] = NONE
            | try (a::r) = (SOME (MATCH_MP th (ASSUME a)) handle HOL_ERR _ => try r)
      in case try asl of SOME th' => chain asl th' | NONE => th end
    else th end;
fun fact th : tactic = fn (asl,w) =>
  let val th' = chain asl th in ASSUME_TAC th' (asl,w) end;
fun factS th : tactic = fn (asl,w) =>
  let val th' = chain asl th in strip_assume_tac th' (asl,w) end;

val normc = TRY_CONV (SIMP_CONV pure_ss [RIGHT_FORALL_IMP_THM]) THENC TRY_CONV (DEPTH_CONV ETA_CONV);
fun normant th = if is_imp_only (concl th) then CONV_RULE (RATOR_CONV (RAND_CONV normc)) th else th;
val rwdR = ref false;
fun mkths asl = let val base = map ASSUME asl
 val eqs = map ASSUME (filter (fn a => !rwdR andalso is_eq a andalso is_var (lhs a) andalso #1 (dest_var (lhs a)) = "dR") asl)
 val extra = if null eqs then [] else List.mapPartial (fn th => let val th2 = REWRITE_RULE eqs th in if aconv (concl th2) (concl th) orelse aconv (concl th2) boolSyntax.T then NONE else SOME th2 end handle _ => NONE) base
 val extra2 = if null eqs then [] else List.mapPartial (fn th => let val th2 = REWRITE_RULE (map SYM eqs) th in if aconv (concl th2) (concl th) orelse aconv (concl th2) boolSyntax.T then NONE else SOME th2 end handle _ => NONE) base
 in map (CONV_RULE normc) (base @ extra @ extra2) end;
fun chain2 ths th0 : thm * int =
  let val thS = SPEC_ALL th0
      val sv = op_set_diff aconv (free_vars (concl thS)) (free_vars (concl th0))
      val th = split_conj_ant (SPEC_ALL (fixR thS)) in
    if is_imp_only (concl th) then
      let val opts = List.mapPartial (fn a => SOME (MATCH_MP (normant th) a) handle HOL_ERR _ => NONE) ths
      in case opts of
           [] => let val ant = fst (dest_imp (concl th))
                     val fv = free_vars ant
                     val bad = List.exists (fn v => List.exists (aconv v) sv) fv
                 in if bad then (print ("NOMATCH: "^(let val s = term_to_string ant in String.substring(s,0,Int.min(160,String.size s)) end)^"\n"); (th0, 1000))
                    else let val _ = print ("SKIP: "^(let val s = term_to_string ant in String.substring(s,0,Int.min(700,String.size s)) end)^"\n") val (r,n) = chain2 ths (UNDISCH th) in (r, n+1000) end end
         | _ => let val rs = map (fn o1 => let val (r,n) = chain2 ths o1 in (r, n-1) end) opts
                    fun best (x as (_,n)) (y as (_,m)) = if n <= m then x else y
                in List.foldl (fn (x,acc) => best acc x) (hd rs) (tl rs) end
      end
    else (if null (!insts) then th0 else fixR thS, 0) end;
fun finish asl th =
  let val ex = List.filter (fn h => not (List.exists (aconv h) asl)) (hyp th)
      val th1 = List.foldl (fn (h,t) => DISCH h t) th ex
      val fvs = free_vars (concl th1)
      val aflv = free_varsl asl
      val gv = List.filter (fn v => not (List.exists (fn a => aconv a v) aflv)) fvs
  in GENL gv th1 end;
fun fact th : tactic = fn (asl,w) =>
  let val ths = mkths asl val (th',n) = chain2 ths th val th'' = finish asl th' val _ = print ("FACT skipped="^Int.toString n^"\n") in ASSUME_TAC th'' (asl,w) end;
fun factS th : tactic = fn (asl,w) =>
  let val ths = mkths asl val (th',n) = chain2 ths th val th'' = finish asl th' val _ = print ("FACTS skipped="^Int.toString n^"\n") in strip_assume_tac th'' (asl,w) end;
val named : (string * thm) list ref = ref [];
fun NT n = valOf (Option.map #2 (List.find (fn (m,_) => m = n) (!named)));
fun factN nm th : tactic = fn (asl,w) =>
  let val ths = mkths asl val (th',n) = chain2 ths th val th'' = finish asl th'
      val _ = print ("FACT "^nm^" skipped="^Int.toString n^"\n")
      val _ = named := (nm, th'') :: List.filter (fn (m,_) => m <> nm) (!named)
  in ASSUME_TAC th'' (asl,w) end;
fun nameA nm : tactic = fn (asl,w) => (named := (nm, ASSUME (hd asl)) :: List.filter (fn (m,_) => m <> nm) (!named); ALL_TAC (asl,w));


val gtm = ``CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv envI) envI (CL_mkFEnv envC) pp (CL_blockNestedBit pp kindsR) posR block out ^Rtup``;


ee (`CL_EnvWF envC` by fs[CL_Model_EnvModel_def]);
ee (`CL_EnvWF envI` by fs[CL_Model_FormersModelAt_def, CL_Model_EnvModel_def]);
ee (Q.SUBGOAL_THEN `?pk uOfD ppsOf. dR = CL_Model_blockDataOf L pp pk uOfD ppsOf` assume_tac >- metis_tac[]);
ee (factS genRecFinal_core_closed);
ee (fact CL_checkBlockPositivity_nfScoped);
ee (fact CL_genRun_tbl_scoped);
ee (`LENGTH (CL_BlockShape_memberNames pp) <= LENGTH (CL_BlockShape_formers pp)` by
   simp[CL_BlockShape_memberNames_def, CL_BlockShape_formers_def]);
ee (factS CL_genScoped_of_run);
ee (fact CL_Model_recStage_of_gen);
ee (factN "find" CL_Model_genRecCtor_find);
ee (factS CL_Model_blockRecLevel_run);
val _ = (insts := [("D0", ``CL_Model_BlockData_toLfp (dR:'V CL_Model_BlockData)``)]);
ee (factS CL_Model_genOutCls);
val _ = (insts := []);
ee (factN "callTy" CL_Model_genCallTy);
ee (factN "args" CL_Model_genArgs_graded);
ee (factN "rhs" CL_Model_genRhs);
ee (factN "rowP" CL_Model_genRowParams);
val _ = (rwdR := true);
ee (factN "csem" CL_Model_genClsSem_run);
ee (factN "rdAll" CL_Model_genClsRd_all);
ee (factN "frameV" CL_Model_genCls_frameV);
ee (factN "minor" CL_Model_genCls_minor);
ee (Q.SUBGOAL_THEN `!c. c < LENGTH (CL_tgtRs out) ==> (CL_Model_tgtMajor out c).member = NONE ==> Dc c = CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp dR) (CL_Model_tgtMajor out c).ind` assume_tac >- simp[]);
ee (factN "classInd" CL_Model_genClassInd);
ee (factN "motNe" CL_Model_genRule_motNe);
ee (factN "idxFit" CL_Model_genMot_idxFit);
ee (factN "coreI" CL_Model_genCls_coreI);
ee (factN "live" CL_Model_genCls_live);

ee (Q.SUBGOAL_THEN `CL_FEnv_ok (CL_mkFEnv envI)` assume_tac >- (MATCH_ACCEPT_TAC CL_FEnv_ok_mkFEnv));
ee (Q.SUBGOAL_THEN `CL_FEnv_ok (CL_mkFEnv envC)` assume_tac >- (MATCH_ACCEPT_TAC CL_FEnv_ok_mkFEnv));

ee (Q.SUBGOAL_THEN `!psi rho c. c < LENGTH (CL_tgtRs out) ==> !xs.
   CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) xs ==>
   CL_List_getD xs (CL_Model_classMotPos ^gtm (CL_Model_genClsOf rd c)) (CL_SetTheory_pt L) <> CL_SetTheory_pt L ==>
   CL_Model_tgtClsLive L dR Dc cvc (FST mpC) envC pp out psi rho xs c` assume_tac);
ee (rpt strip_tac >> factS (Q.SPEC `c` (NT "rdAll")) >> factS (Q.SPECL [`psi`,`rho`,`c`] (NT "idxFit")) >>
  `oEL c (CL_tgtRs out) = SOME (EL c (CL_tgtRs out))` by simp[oEL_THM] >>
  qpat_assum `CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV _ _ _ _ _ _) xs` (fn th => assume_tac (MATCH_MP (UNDISCH (SPEC_ALL CL_Semantics_SpineFit_length_eq)) th)) >>
  factS CL_Model_blockRulePdomsAV_length >>
  `LENGTH xs = CL_BlockShape_rulePrefixAt pp c` by (qpat_x_assum `LENGTH xs = LENGTH (CL_Model_blockRulePdomsAV _ _ _ _ _ _)` (fn th1 => qpat_x_assum `!psi. LENGTH _ = CL_BlockShape_rulePrefixAt pp c` (fn th2 => PURE_ONCE_REWRITE_TAC [th1] >> ACCEPT_TAC (SPEC_ALL th2)))) >>
  `LENGTH xs = CL_Model_tgtRP pp c` by simp[CL_Model_tgtRP_def, CL_BlockShape_rulePrefixAt_def] >>
  factS (Q.SPEC `c` (NT "coreI")) >>
  factS (Q.SPEC `c` (NT "live")) >>
  qpat_assum `dR = _` (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >> first_assum ACCEPT_TAC);
ee (nameA "liveM");

ee (Q.SUBGOAL_THEN `!psi rho c. c < LENGTH (CL_tgtRs out) ==> !j. j < CL_Model_blockRecNCt (CL_tgtRs out) c ==> !xs fs.
   CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) xs ==>
   CL_Semantics_SpineFit L (CL_Semantics_consList xs rho) (CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j) fs ==>
   CL_List_getD xs (CL_Model_classMotPos ^gtm (CL_Model_genClsOf rd c)) (CL_SetTheory_pt L) <> CL_SetTheory_pt L ==>
   LENGTH (CL_Model_tgtEsAV pp out (FST mpC) envC psi c j) = (CL_Model_tgtMajor out c).nIdx` assume_tac);
ee (rpt strip_tac >>
  qpat_assum `CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV _ _ _ _ _ _) xs` (fn th => assume_tac (MATCH_MP (UNDISCH (SPEC_ALL CL_Semantics_SpineFit_length_eq)) th)) >>
  factS (Q.SPECL [`psi`,`rho`,`c`] (NT "liveM")) >>
  fact CL_Semantics_SpineFit_append >>
  factS (Q.SPEC `c` (NT "rdAll")) >>
  (fn g => let val th = Q.SPECL [`psi`,`rho`] (NT "csem") val th' = REWRITE_RULE [CL_Model_GenClsDec_def] th
               val dec = List.nth (CONJUNCTS th', 2) in factS dec g end) >>
  qpat_assum `CL_Semantics_isOfW L _ _ _ = MAP _ _` (fn th => assume_tac (REWRITE_RULE [LENGTH_MAP, UNDISCH (SPEC_ALL CL_Model_isOfW_length)] (AP_TERM ``LENGTH:'V list -> num`` th))) >>
  qpat_assum `CL_Model_GenClsRd L envC mpC (CL_Model_blockDataOf _ _ _ _ _) _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_GenClsRd_def]) >>
  qpat_assum `CL_Model_tgtClsNIdx _ _ _ _ = LENGTH _` (fn h1 => qpat_assum `CL_Model_tgtClsNIdx _ _ _ _ = (CL_Model_tgtMajor _ _).nIdx` (fn h2 => ACCEPT_TAC (TRANS (SYM h1) h2))));
ee (nameA "lenEs");

ee (Q.SUBGOAL_THEN `!psi rho. CL_Model_GenPreSem L envC pp out mpC dR Dc mc cvc ^gtm rd psi rho` assume_tac);
ee (rpt gen_tac >> strip_assume_tac (Q.SPECL [`psi`,`rho`] (NT "csem")) >> REWRITE_TAC [CL_Model_GenPreSem_def] >> qpat_assum `dR = _` (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >> rpt conj_tac);
ee (first_assum ACCEPT_TAC);
ee (first_assum ACCEPT_TAC);
ee (first_assum ACCEPT_TAC);
ee (first_assum ACCEPT_TAC);
ee (rpt strip_tac >> factS CL_Model_spineFit_append_at >>
  Q.SUBGOAL_THEN `!c. c < LENGTH (CL_tgtRs out) ==> L.Mem (CL_List_getD (MAP a (COUNT_LIST (LENGTH (CL_tgtRs out)))) c (CL_SetTheory_pt L)) (CL_Semantics_interp L rho (CL_Model_blockRecTyAV (FST mpC) envC (CL_tgtRs out) psi c))` assume_tac);
ee (rpt strip_tac >> simp[CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_MAP, LENGTH_MAP, LENGTH_COUNT_LIST, EL_COUNT_LIST] >> qpat_assum `envC = _` (fn eq => PURE_ONCE_REWRITE_TAC [GSYM eq]) >> qpat_x_assum `!c. c < LENGTH (CL_tgtRs out) ==> L.Mem (a c) _` irule >> simp[]);
ee (Q.SUBGOAL_THEN `LENGTH (MAP a (COUNT_LIST (LENGTH (CL_tgtRs out)))) = LENGTH (CL_tgtRs out)` assume_tac >- simp[LENGTH_MAP, LENGTH_COUNT_LIST]);
ee (factS (Q.SPECL [`psi`,`rho`,`MAP a (COUNT_LIST (LENGTH (CL_tgtRs out)))`] (NT "motNe")) >>
    factS (Q.SPECL [`psi`,`rho`,`c`] (NT "liveM")) >> qpat_assum `dR = _` (fn eq => first_assum (fn th => ACCEPT_TAC (REWRITE_RULE [eq] th))));
ee (CONV_TAC normc >> ACCEPT_TAC (CONV_RULE normc (Q.SPECL [`psi`,`rho`] (NT "callTy"))));
ee (rpt strip_tac >> factS (Q.SPECL [`psi`,`rho`,`c`] (NT "minor")) >> first_assum ACCEPT_TAC);
ee (qpat_assum `dR = _` (fn eq => ACCEPT_TAC (REWRITE_RULE [eq] (Q.SPECL [`psi`,`rho`] (NT "classInd")))));
ee (nameA "hsem");

ee (factN "pre" CL_Model_genRecPre_run);
ee (fact CL_Model_genRecHeqB);
ee (fact CL_Model_genRecHeqP);
ee (factN "prefRead" CL_Model_genRulePrefRead);
ee (factN "fieldRead" CL_Model_genRuleFieldRead);
ee (assume_tac (SPEC ``FST (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`` (NT "fieldRead")));
ee (factN "hdataS" CL_Model_genRecHdataS);
ee (factN "seam" CL_Model_genRecCtor_seam);
ee (fact CL_Model_blockRecLeafOk_of);



ee (Q.SUBGOAL_THEN `!psi rho. CL_Model_GenClsSplit L envC pp out mpC dR Dc mc cvc psi rho` assume_tac);
ee (rpt gen_tac >> strip_assume_tac (Q.SPECL [`psi`,`rho`] (NT "csem")) >> qpat_assum `dR = _` (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >> first_assum ACCEPT_TAC);
ee (Q.SUBGOAL_THEN `!psi rho. CL_Model_GenClsDec L envC pp out mpC dR Dc mc cvc psi rho` assume_tac);
ee (rpt gen_tac >> strip_assume_tac (Q.SPECL [`psi`,`rho`] (NT "csem")) >> qpat_assum `dR = _` (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >> first_assum ACCEPT_TAC);
ee (Q.SUBGOAL_THEN `!psi rho. CL_Model_GenClsDecInv L envC pp out mpC dR Dc mc cvc psi rho` assume_tac);
ee (rpt gen_tac >> strip_assume_tac (Q.SPECL [`psi`,`rho`] (NT "csem")) >> qpat_assum `dR = _` (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >> first_assum ACCEPT_TAC);
ee (Q.SUBGOAL_THEN `!psi rho. CL_Model_GenClsBack L envC pp out mpC dR Dc mc cvc psi rho` assume_tac);
ee (rpt gen_tac >> strip_assume_tac (Q.SPECL [`psi`,`rho`] (NT "csem")) >> qpat_assum `dR = _` (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >> first_assum ACCEPT_TAC);
fun ant1 th = fst (dest_imp (concl th));
ee (fn g => SUBGOAL_THEN (ant1 (NT "hdataS")) assume_tac g);
ee (rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  `j < LENGTH (CL_tgtRs out)` by fs[oEL_THM, AllCaseEqs()] >>
  factS (Q.SPEC `j` (NT "rdAll")) >>
  Cases_on `(CL_Model_tgtMajor out j).member`);
ee (Q.SUBGOAL_THEN `(CL_tgtMajorsOf out j).member = NONE` assume_tac >- (PURE_REWRITE_TAC [GSYM genRecFinal_tgtMajor] >> first_assum ACCEPT_TAC));
ee (factS (Q.SPECL [`pp`,`CL_tgtMajorsOf out`,`j`,`r`] CL_tgtFireOf_of_out));
ee (qpat_assum `!c. c < LENGTH (CL_tgtRs out) ==> (CL_Model_tgtMajor out c).member = NONE ==> CL_Model_TgtOutCls _ _ _ _ _ _ _` (fn th => factS (Q.SPEC `j` th)));
ee (factN "rows3out" CL_Model_genRows3_out);
ee (irule (NT "rows3out"));
ee (simp[] >> first_assum ACCEPT_TAC);
ee (rename1 `(CL_Model_tgtMajor out j).member = SOME t`);
ee (factN "rows3mem" CL_Model_genRows3_mem);
ee (irule (NT "rows3mem"));
ee (fs[CL_tgtFireOf_def, GSYM genRecFinal_tgtMajor]);
ee (nameA "hrow3");

ee (factN "hdataS2" (NT "hdataS"));
ee (factN "nodup" CL_recStageG_nodup);
ee (factN "shape" CL_recRulesShape_tgt);
ee (factN "ctorIn" CL_Model_genRecCtor_in);
ee (factN "htower" CL_Model_genRecHtower);
ee (factN "ncTge" CL_Model_blockRecNCt_ge);
ee (factN "tyZ" CL_Model_genRecTyZ);
ee (factN "nestedRead" CL_GenRecRun_fire_nestedRead);
ee (factN "dataR" CL_Model_blockRecStaged_dataR);
ee (PURE_REWRITE_TAC [CL_Model_BlockRecStagedT_def, CL_consBlockRecsT_eq_R]);
ee (irule (NT "dataR"));
ee (rpt conj_tac);
fun gh () = let val (_,w) = top_goal() val s = term_to_string w in print ("HEAD: "^String.substring(s,0,Int.min(230,String.size s))^"\n") end;

fun fdiff a b = 0;
val env3 = ``CL_consBlockRecsR (CL_tgtRulesR pp (CL_tgtMajorsOf out)) pp 0 (CL_tgtRs out) envC``;
ee (CONV_TAC normc >> ACCEPT_TAC (CONV_RULE normc (SPEC env3 (NT "htower"))));
fun acc th = CONV_TAC normc >> ACCEPT_TAC (CONV_RULE normc th);
ee (acc (NT "tyZ"));
ee (acc (NT "ctorIn"));
ee (qexistsl_tac [`\x:CL_Name -> num. CL_Model_genRbAV ^gtm rd`,
   `\j i psi. CL_Model_blockRecCtorTy (FST mpC) envC (CL_tgtRs out) j i psi`,
   `CL_Model_tgtEsAV pp out (FST mpC) envC`, `CL_Model_tgtFdomsAV pp out (FST mpC) envC`,
   `CL_tgtFireOf pp (CL_tgtMajorsOf out)`,
   `\psi. CL_Model_genIhsAV (FST mpC) envC (LENGTH (CL_tgtRs out)) ^gtm rd psi`,
   `CL_Model_tgtMkAV pp out (FST mpC) envC`, `CL_Model_blockRecNCt (CL_tgtRs out)`,
   `\j. (CL_tgtMajorsOf out j).nPc`, `\psi. CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi`, `s`]);
ee (rpt conj_tac);
val bn = DEPTH_CONV BETA_CONV THENC normc;
val accAsm : tactic = CONV_TAC bn >> first_assum (fn th => ACCEPT_TAC (CONV_RULE bn th));
fun step nm tac = (ee tac; print ("SOLVED "^nm^"\n")) handle _ => (print ("UNSOLVED "^nm^"\n"); ());
fun tryAll n = if n = 0 then () else (ee accAsm; print "asm-solved\n"; tryAll (n-1)) handle _ => (print "STOP\n"; gh());
tryAll 12;
ee (CONV_TAC bn >> rpt strip_tac >> factS CL_Model_blockRulePdomsAV_length >> first_assum (fn th => ACCEPT_TAC (SPEC_ALL th)));
tryAll 12;
ee (factN "raZ" CL_Model_genRuleRaZ);
val raz_tac : tactic = fn (asl,w) =>
  let val t = HolKernel.find_term (fn t => (let val (f,_) = strip_comb t in is_const f andalso #Name (dest_thy_const f) = "CL_Model_blockRecAcv" end handle _ => false)) w
      val args = snd (strip_comb t)
      val sf = List.nth (args,3) and eqs = List.nth (args,4)
      val th = SPECL [``CL_tgtRulesR pp (CL_tgtMajorsOf out)``, sf, eqs] (NT "raZ")
  in (CONV_TAC bn >> ACCEPT_TAC (CONV_RULE bn th)) (asl,w) end;
ee raz_tac;
tryAll 12;
ee (acc (SPEC ``CL_tgtRs out`` (NT "ncTge")));
tryAll 12;
ee (acc (Q.SPECL [`pp`,`out`] (NT "shape")));
tryAll 12;
ee (REWRITE_TAC [CL_Model_NestedFiresOk_def] >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
    mp_tac (Q.SPECL [`j`,`r`] (NT "nestedRead")) >> impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspecl_then [`lvls`,`pins`] mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
    REWRITE_TAC [CL_NestedRead_def] >> strip_tac >> rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE (qexistsl_tac [`pre'`,`dom`,`body`,`D`] >> fs[]) ORELSE fs[]));
ee (REWRITE_TAC [CL_Model_AtStreamRules_def] >> rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt strip_tac >>
    CONV_TAC (DEPTH_CONV BETA_CONV) >>
    mp_tac (Q.SPECL [`j`,`r`] (NT "nestedRead")) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac);
ee (mp_tac (Q.SPECL [`j`,`r`] (NT "seam")) >> impl_tac >- first_assum ACCEPT_TAC >> disch_then (qspecl_then [`i`,`ctor`] mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `j < LENGTH (CL_tgtRs out)` by fs[oEL_THM, AllCaseEqs()] >> factS (Q.SPEC `j` (NT "rdAll")) >> Cases_on `(CL_Model_tgtMajor out j).member`);
ee (Q.SUBGOAL_THEN `(CL_tgtMajorsOf out j).member = NONE` assume_tac >- (PURE_REWRITE_TAC [GSYM genRecFinal_tgtMajor] >> first_assum ACCEPT_TAC));
ee (factS (Q.SPECL [`pp`,`CL_tgtMajorsOf out`,`j`,`r`] CL_tgtFireOf_of_out));
ee (factN "outExtra" CL_Model_genOutExtra);
ee (PURE_REWRITE_TAC [genRecFinal_tgtK]);
ee (irule (REWRITE_RULE [genRecFinal_tgtMajor] (NT "outExtra")));
ee (rpt conj_tac);
ee (simp[]);
ee (simp[] >> first_assum ACCEPT_TAC);
ee (simp[]);
ee (mp_tac (Q.SPECL [`j`,`r`] (NT "nestedRead")) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
    factS CL_Model_recStagePinsOk >> first_assum (fn th => ACCEPT_TAC (SPEC_ALL th)));
ee (Q.SUBGOAL_THEN `(CL_tgtMajorsOf out j).member = SOME x` assume_tac >- (PURE_REWRITE_TAC [GSYM genRecFinal_tgtMajor] >> first_assum ACCEPT_TAC));
ee (factS CL_Model_genMemAt_of);
ee (factN "memExtra" CL_Model_genMemExtra);
ee (PURE_REWRITE_TAC [genRecFinal_tgtK] >> irule (REWRITE_RULE [genRecFinal_tgtMajor] (NT "memExtra")));
ee (rpt conj_tac >> simp[]);
ee (fs[CL_tgtFireOf_def, GSYM genRecFinal_tgtMajor]);
ee (REWRITE_TAC [CL_Model_AtStreamRules_def] >> rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt strip_tac >>
    CONV_TAC (DEPTH_CONV BETA_CONV));
ee (mp_tac (Q.SPECL [`j`,`r`] (NT "nestedRead")) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
    factS CL_Model_recStagePinsOk >> first_assum (fn th => ACCEPT_TAC (SPEC_ALL th)));
val spec_se : thm -> tactic = fn th => fn (asl,w) =>
  let val args = snd (strip_comb w)
      val s = List.nth (args,6) and eqs = List.nth (args,7)
      val th' = SPECL [s, eqs] th
  in (CONV_TAC bn >> ACCEPT_TAC (CONV_RULE bn th')) (asl,w) end;
ee (Q.SUBGOAL_THEN `!c. c < LENGTH (CL_tgtRs out) ==> pp.nP <= CL_BlockShape_rulePrefixAt pp c /\ ?cvI. CL_Model_GenClsRd L envC mpC dR Dc mc cvc pp out c cvI` assume_tac);
ee (rpt strip_tac >> factS (Q.SPEC `c` (NT "rdAll")) >> TRY (first_assum ACCEPT_TAC) >> qexists_tac `cvI` >> qpat_assum `dR = _` (fn eq => PURE_ONCE_REWRITE_TAC [eq]) >> first_assum ACCEPT_TAC);
ee (factN "fit1" CL_Model_genRecFit1);
ee (factN "fit2" CL_Model_genRecFit2);
ee (factN "fitOf" CL_Model_genRecFit_of);
ee (spec_se (NT "fitOf"));
ee (CONV_TAC bn >> ACCEPT_TAC (CONV_RULE bn (NT "hdataS2")));

val genRecStage_thm = proofManagerLib.top_thm();

(* Lean: ConLeche.Model.genRecStage  Model_Inductives_GenRecFinal.lean:58 *)
Theorem CL_Model_genRecStage:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (block:CL_ConstantInfo list) (envC:CL_Env) (envI:CL_Env) (pp:CL_BlockShape)
      (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
      (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
      (dR:'V CL_Model_BlockData) (isRecR:bool)
      (A:num -> (CL_Name -> num) -> CL_Term_Term)
      (kindsR:CL_NestFieldKind list list list) (nfsR:CL_Expr list list) (posR:CL_NestState).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_Model_GenRecCtx L FF block envC envI pp out mpC dR isRecR A kindsR nfsR posR ==>
       (!(rc:CL_RecShape). MEM rc pp.recs ==> ~MEM rc.cvR.name CL_reservedBasisNames) ==>
       CL_Model_BlockRecStagedT L envC pp out mpC)
Proof
  ACCEPT_TAC genRecStage_thm
QED
