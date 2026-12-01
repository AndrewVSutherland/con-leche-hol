Theory CL3_Model_Inductives_TargetClasses_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_TargetRuleData_1
  CL3_Kernel_Inductives_BlockShape_1 CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.tgtClsNIdx_out  Model_Inductives_TargetClasses.lean:225 *)
Theorem CL_Model_tgtClsNIdx_out:
  !(d:'V CL_Model_BlockData) (p:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (c:num).
    (CL_Model_tgtMajor out c).member = NONE ==>
    CL_Model_tgtClsNIdx d p out c = (CL_Model_tgtMajor out c).nIdx
Proof
  simp [CL_Model_tgtClsNIdx_def]
QED
