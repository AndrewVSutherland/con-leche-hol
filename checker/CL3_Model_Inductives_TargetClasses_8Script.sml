Theory CL3_Model_Inductives_TargetClasses_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr CLT_Prelude
  CLT3_Kernel_Env CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_12
  CL3_Model_Inductives_BlockRecData_13 CL3_Model_Inductives_BlockRecData_14
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRecData_16
  CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_BlockRecData_18 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_4 CL3_Model_Inductives_BlockRecPreRun_5
  CL3_Model_Inductives_BlockRecPreRun_6 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_8 CL3_Model_Inductives_BlockRecPreRun_9
  CL3_Model_Inductives_BlockRecPreRun_10 CL3_Model_Inductives_BlockRecPreRun_11
  CL3_Model_Inductives_BlockRecPreRun_12 CL3_Model_Inductives_BlockRecPreRun_13
  CL3_Model_Inductives_BlockRecPreRun_14 CL3_Model_Inductives_BlockRecPreRun_15
  CL3_Model_Inductives_BlockRecPreRun_16 CL3_Model_Inductives_BlockRecPreRun_17
  CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.tgtRule_exists  Model_Inductives_TargetClasses.lean:234 *)
Theorem CL_Model_tgtRule_exists:
  !(envC:CL_Env) (FF:num) (pp:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list).
    CL_RecStageG CL_CheckMode_verified FF envC pp rs ==>
    (!(c:num).
       c < LENGTH rs ==>
       (!(j:num).
          j < CL_Model_blockRecNCt rs c ==>
          (?(ctor:CL_ConstantVal # num) (rhs:CL_Expr).
             oEL j (SND (SND (SND (EL c rs)))) = SOME ctor /\ oEL j (FST (SND (EL c rs))) = SOME rhs)))
Proof
  rpt strip_tac >>
  `oEL c rs = SOME (EL c rs)` by simp [oEL_EQ_EL] >>
  `j < LENGTH (SND (SND (SND (EL c rs))))` by
    fs [CL_Model_blockRecNCt_def, CL_List_getD_def, CL_Option_getD_def] >>
  `LENGTH (FST (SND (EL c rs))) = LENGTH (SND (SND (SND (EL c rs))))` by
    metis_tac [CL_Model_recStage_rulesLen] >>
  simp [oEL_THM]
QED
