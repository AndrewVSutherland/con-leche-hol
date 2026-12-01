Theory CL3_Model_Inductives_TargetClasses_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT_Verify_Level
  CLT3_Kernel_Inductives_BlockShape CLT_SetTheory_Core CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_TargetRuleData_1 CL3_Kernel_Inductives_BlockShape_1
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.tgtClsInj_mem  Model_Inductives_TargetClasses.lean:197 *)
Theorem CL_Model_tgtClsInj_mem:
  !(d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (p:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (psi:CL_Name -> num) (c:num).
    IS_SOME (CL_Model_tgtMajor out c).member ==>
    CL_Model_tgtClsInj d Dc mc cvc p out psi c = d.inj psi (CL_BlockShape_recTgtAt p c)
Proof
  simp [CL_Model_tgtClsInj_def, CL_Model_tgtClsD_def,
        CL_Model_tgtClspsi_def, CL_Model_tgtClsM_def, CL_Model_BlockData_toLfp_def]
QED

(* Lean: ConLeche.Model.tgtClsU_mem  Model_Inductives_TargetClasses.lean:203 *)
Theorem CL_Model_tgtClsU_mem:
  !(d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (p:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (psi:CL_Name -> num) (c:num).
    IS_SOME (CL_Model_tgtMajor out c).member ==>
    CL_Model_tgtClsU d Dc mc cvc p out psi c = d.uM (CL_BlockShape_recTgtAt p c) psi
Proof
  simp [CL_Model_tgtClsU_def, CL_Model_tgtClsD_def,
        CL_Model_tgtClspsi_def, CL_Model_tgtClsM_def, CL_Model_BlockData_toLfp_def]
QED

(* Lean: ConLeche.Model.tgtClsNIdx_mem  Model_Inductives_TargetClasses.lean:209 *)
Theorem CL_Model_tgtClsNIdx_mem:
  !(d:'V CL_Model_BlockData) (p:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (c:num).
    IS_SOME (CL_Model_tgtMajor out c).member ==>
    CL_Model_tgtClsNIdx d p out c = CL_Model_BlockData_nIdxAt d (CL_BlockShape_recTgtAt p c)
Proof
  simp [CL_Model_tgtClsNIdx_def]
QED

(* Lean: ConLeche.Model.tgtClsTup_mem  Model_Inductives_TargetClasses.lean:213 *)
Theorem CL_Model_tgtClsTup_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (p:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (psi:CL_Name -> num) (c:num).
       IS_SOME (CL_Model_tgtMajor out c).member ==>
       (!(is:'V list).
          CL_Model_tgtClsTup L d Dc mc cvc p out psi c is =
            CL_Model_BlockData_tup L d psi (CL_BlockShape_recTgtAt p c) is))
Proof
  simp [CL_Model_tgtClsTup_def, CL_Model_tgtClsU_mem, CL_Model_BlockData_tup_def]
QED
