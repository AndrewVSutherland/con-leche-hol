Theory CL3_Verify_Cached_GenRecC_35
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_CoreC CLT3_Kernel_Error CLT3_Kernel_Name CLT3_Cached_CheckerC CLT_Kernel_Name
  CLT3_Kernel_CoreDefs CLT3_Kernel_Inductives_BlockShape CLT3_Cached_IndPositivity
  CLT3_Kernel_Inductives_BlockTail CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Cached_IndPass CLT3_Kernel_Core
  CLT_Kernel_Env CLT3_Kernel_CheckerBase CLT3_Cached_StateC CL3_Verify_Cached_WalkersC_1 CL3_Verify_CheckerF_1
  CL3_Verify_CheckerF_2 CL3_Verify_CheckerF_3 CL3_Kernel_DeclCheck_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Kernel_Inductives_BlockTail_1 CL3_Kernel_CheckerBase_1 CL3_Verify_Cached_GenRecC_1
  CL3_Verify_Cached_GenRecC_2 CL3_Verify_Cached_GenRecC_3 CL3_Verify_Cached_GenRecC_4
  CL3_Verify_Cached_GenRecC_5 CL3_Verify_Cached_GenRecC_6 CL3_Verify_Cached_GenRecC_7
  CL3_Verify_Cached_GenRecC_8 CL3_Verify_Cached_GenRecC_9 CL3_Verify_Cached_GenRecC_10
  CL3_Verify_Cached_GenRecC_11 CL3_Verify_Cached_GenRecC_12 CL3_Verify_Cached_GenRecC_13
  CL3_Verify_Cached_GenRecC_14 CL3_Verify_Cached_GenRecC_15 CL3_Verify_Cached_GenRecC_16
  CL3_Verify_Cached_GenRecC_17 CL3_Verify_Cached_GenRecC_18 CL3_Verify_Cached_GenRecC_19
  CL3_Verify_Cached_GenRecC_20 CL3_Verify_Cached_GenRecC_21 CL3_Verify_Cached_GenRecC_22
  CL3_Verify_Cached_GenRecC_23 CL3_Verify_Cached_GenRecC_24 CL3_Verify_Cached_GenRecC_25
  CL3_Verify_Cached_GenRecC_26 CL3_Verify_Cached_GenRecC_27 CL3_Verify_Cached_GenRecC_28
  CL3_Verify_Cached_GenRecC_29 CL3_Verify_Cached_GenRecC_30 CL3_Verify_Cached_GenRecC_31
  CL3_Verify_Cached_GenRecC_32 CL3_Verify_Cached_GenRecC_33 CL3_Verify_Cached_GenRecC_34
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.reduceMemberS_eq  Verify_Cached_GenRecC.lean:1604 *)
Theorem CL_Cached_reduceMemberS_eq:
  !(env:CL_Env) (ms:CL_MemberShape) (nP:num).
    CL_Cached_reduceMemberS CL_CheckMode_verified (CL_mkFEnv env) ms nP =
      CL_reduceMember_CheckCM (CL_Cached_sharedOpsC CL_CheckMode_verified (CL_mkFEnv env)) env ms nP
Proof
  simp [CL_Cached_reduceMemberS_def, CL_reduceMember_CheckCM_def,
        CL_Cached_reducedFormerC_eq, CL_Cached_checkConstantValC_eq,
        CL_checkConstantValF_eq_CheckCM, CL_FEnv_ok_mkFEnv, CL_mkFEnv_env] >>
  simp [CL_Cached_sharedOpsC_def, CL_Cached_opB_def]
QED
