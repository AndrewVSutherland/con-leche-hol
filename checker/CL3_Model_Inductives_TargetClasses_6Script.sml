Theory CL3_Model_Inductives_TargetClasses_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Verify_Level CLT3_Kernel_Inductives_BlockShape CL3_Model_Inductives_TargetIhData_1
  CL3_Model_Inductives_TargetIhData_2 CL3_Model_Inductives_TargetOutRows_1 CL3_Model_Inductives_TargetOutRows_2
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Kernel_Inductives_BlockShape_1 CL3_Model_Inductives_TargetClasses_1
  CL3_Model_Inductives_TargetClasses_2 CL3_Model_Inductives_TargetClasses_3
  CL3_Model_Inductives_TargetClasses_4 CL3_Model_Inductives_TargetClasses_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.tgtClsFit_mem  Model_Inductives_TargetClasses.lean:217 *)
Theorem CL_Model_tgtClsFit_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (envC:CL_Env) (p:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (psi:CL_Name -> num) (rho:num -> 'V) (c:num).
       IS_SOME (CL_Model_tgtMajor out c).member ==>
       (!(xs:'V list) (i:'V) (j:num) (fs:'V list).
          CL_Model_tgtClsFit L d Dc mc cvc acval envC p out psi rho xs c i j fs <=>
            CL_Model_blockHoleFitRel L d psi rho (CL_BlockShape_recTgtAt p) xs c i j fs))
Proof
  rpt strip_tac >>
  simp [CL_Model_tgtClsFit_def, CL_Model_tgtClsD_def,
        CL_Model_tgtClspsi_def, CL_Model_tgtClsFr_def, CL_Model_tgtClsM_def,
        CL_Model_blockHoleFitRel_def]
QED
