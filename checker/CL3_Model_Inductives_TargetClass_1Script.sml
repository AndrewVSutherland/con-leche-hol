Theory CL3_Model_Inductives_TargetClass_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT3_Kernel_FEnv
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Error CLT3_Kernel_Inductives_FieldTele CLT_Kernel_Level
  CLT3_Kernel_CheckerBase CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4
  CL3_Model_Cover_5 CL3_Verify_EnvBound_1 CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.targetCtorsOf_mkFEnv  Model_Inductives_TargetClass.lean:42 *)
Theorem CL_Model_targetCtorsOf_mkFEnv:
  !(env:CL_Env) (II:CL_Name).
    CL_targetCtorsOf (CL_mkFEnv env) II = CL_nestContainer (CL_Model_envCtx env) II
Proof
  rpt gen_tac >>
  ‘CL_FEnv_findQ (CL_mkFEnv env) = CL_Env_findQ env’ by
    simp [FUN_EQ_THM, CL_mkFEnv_findQ] >>
  simp [CL_targetCtorsOf_def, CL_Model_envCtx_def]
QED

(* Lean: ConLeche.Model.targetOutsideInst_find  Model_Inductives_TargetClass.lean:48 *)
Theorem CL_Model_targetOutsideInst_find:
  !(ops:CL_CheckerOps_CheckM) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(II:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (r:num # CL_Level).
       CL_targetOutsideInst_CheckM ops fe II us ds = CL_Except_ok r ==>
       (?(cvI:CL_ConstantVal) (caps:CL_IndCaps).
          CL_FEnv_findQ fe II = SOME (CL_ConstantInfo_indInfo cvI caps)))
Proof
  rpt strip_tac >>
  Cases_on ‘CL_FEnv_findQ fe II’ >>
  gvs [CL_targetOutsideInst_CheckM_def] >>
  Cases_on ‘x’ >> gvs [CL_targetOutsideInst_CheckM_def]
QED
