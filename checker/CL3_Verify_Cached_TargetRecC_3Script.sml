Theory CL3_Verify_Cached_TargetRecC_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Verify_Inductives_NestedRead CLT3_Kernel_FEnv CLT_Kernel_ExprOps
  CLT_Kernel_CoreDefs CL_Verify_EnvWF_1 CLT_Verify_EnvWF CLT_Kernel_Level CL3_Verify_EnvBound_1
  CL3_Verify_Cached_TargetRecC_1 CL3_Verify_Cached_TargetRecC_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.find_closed  Verify_Cached_TargetRecC.lean:76 *)
Theorem CL_Cached_find_closed:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(II:CL_Name) (cv:CL_ConstantVal) (caps:CL_IndCaps).
       CL_FEnv_findQ (CL_mkFEnv env) II = SOME (CL_ConstantInfo_indInfo cv caps) ==>
       ~CL_Expr_hasFvar cv.type)
Proof
  rw [CL_mkFEnv_findQ, CL_EnvWF_def] >>
  drule CL_Env_findQ_mem >> strip_tac >>
  `CL_ConstWF env (CL_ConstantInfo_indInfo cv caps)` by metis_tac [] >>
  fs [CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def]
QED
