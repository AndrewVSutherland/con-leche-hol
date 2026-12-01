Theory CL3_Model_Inductives_GenRecClasses_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Env
  CL3_Kernel_Inductives_ClassRead_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_TargetClass_1 CL3_Model_Inductives_TargetClass_2 CL3_Model_Inductives_GenRecClasses_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem oEL_map_local[local]:
  !j xs f. oEL j (MAP f xs) = OPTION_MAP f (oEL j xs)
Proof
  rpt gen_tac >> Cases_on `j < LENGTH xs` >> simp [oEL_THM, EL_MAP]
QED

(* Lean: ConLeche.Model.tgtRs_getElem?  Model_Inductives_GenRecClasses.lean:158 *)
Theorem CL_Model_tgtRs_getElemQ:
  !(out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
    oEL j (CL_tgtRs out) = SOME r ==>
    (?(t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       oEL j out = SOME t /\
       r = (FST t, (SND (SND t), ((FST (SND t)).nIdx, (FST (SND t)).ctors))) /\
       CL_tgtMajorsOf out j = FST (SND t))
Proof
  rpt gen_tac >> Cases_on `oEL j out` >>
  simp [CL_tgtRs_def, oEL_map_local, CL_tgtMajorsOf_def,
        CL_List_getD_def, CL_Option_getD_def] >> metis_tac []
QED
