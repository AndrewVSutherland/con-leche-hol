Theory CL3_Verify_Inductives_BlockRecRun_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Name
  CL3_Verify_Inductives_BlockRecRun_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.RecTyGen.nP_le  Verify_Inductives_BlockRecRun.lean:88 *)
Theorem CL_RecTyGen_nP_le:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (nested:bool) (ri:num) (rc:CL_RecShape) (cvRi:CL_ConstantVal) (nIdx:num) (u:CL_Level) (E:CL_Expr list # CL_Expr # CL_Expr # CL_Expr # CL_ConstantVal).
    CL_RecTyGen mode FF env p nested ri rc cvRi nIdx u (FST E) (FST (SND E)) (FST (SND (SND E)))
      (FST (SND (SND (SND E))))
      (SND (SND (SND (SND E)))) ==>
    p.nP <= CL_BlockShape_rulePrefixAt p ri
Proof
  simp [CL_RecTyGen_def]
QED

(* Lean: ConLeche.RecTyGen.mI_eq  Verify_Inductives_BlockRecRun.lean:91 *)
Theorem CL_RecTyGen_mI_eq:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (nested:bool) (ri:num) (rc:CL_RecShape) (cvRi:CL_ConstantVal) (nIdx:num) (u:CL_Level) (E:CL_Expr list # CL_Expr # CL_Expr # CL_Expr # CL_ConstantVal).
    CL_RecTyGen mode FF env p nested ri rc cvRi nIdx u (FST E) (FST (SND E)) (FST (SND (SND E)))
      (FST (SND (SND (SND E))))
      (SND (SND (SND (SND E)))) ==>
    CL_BlockShape_majorIdxAt p ri = CL_BlockShape_rulePrefixAt p ri + nIdx
Proof
  simp [CL_RecTyGen_def]
QED

(* Lean: ConLeche.RecTyGen.name_eq  Verify_Inductives_BlockRecRun.lean:94 *)
Theorem CL_RecTyGen_name_eq:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (nested:bool) (ri:num) (rc:CL_RecShape) (cvRi:CL_ConstantVal) (nIdx:num) (u:CL_Level) (E:CL_Expr list # CL_Expr # CL_Expr # CL_Expr # CL_ConstantVal).
    CL_RecTyGen mode FF env p nested ri rc cvRi nIdx u (FST E) (FST (SND E)) (FST (SND (SND E)))
      (FST (SND (SND (SND E))))
      (SND (SND (SND (SND E)))) ==>
    cvRi.name = rc.cvR.name
Proof
  rw [CL_RecTyGen_def, CL_ConstChecked_def]
QED

(* Lean: ConLeche.RecTyGen.lps_eq  Verify_Inductives_BlockRecRun.lean:97 *)
Theorem CL_RecTyGen_lps_eq:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (nested:bool) (ri:num) (rc:CL_RecShape) (cvRi:CL_ConstantVal) (nIdx:num) (u:CL_Level) (E:CL_Expr list # CL_Expr # CL_Expr # CL_Expr # CL_ConstantVal).
    CL_RecTyGen mode FF env p nested ri rc cvRi nIdx u (FST E) (FST (SND E)) (FST (SND (SND E)))
      (FST (SND (SND (SND E))))
      (SND (SND (SND (SND E)))) ==>
    cvRi.levelParams = rc.cvR.levelParams
Proof
  rw [CL_RecTyGen_def, CL_ConstChecked_def]
QED
