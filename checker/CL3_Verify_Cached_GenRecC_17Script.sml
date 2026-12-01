Theory CL3_Verify_Cached_GenRecC_17
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_Inductives_GenRec CLT3_Kernel_FEnv CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_CheckerBase CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2 CL3_Verify_Cached_GenRecC_3
  CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5 CL3_Verify_Cached_GenRecC_6
  CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8 CL3_Verify_Cached_GenRecC_9
  CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11 CL3_Verify_Cached_GenRecC_12
  CL3_Verify_Cached_GenRecC_13 CL3_Verify_Cached_GenRecC_14 CL3_Verify_Cached_GenRecC_15
  CL3_Verify_Cached_GenRecC_16
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.classRecTysOk_nil_left  Verify_Cached_GenRecC.lean:569 *)
Theorem CL_Cached_classRecTysOk_nil_left_CheckM:
  !(ops:CL_CheckerOps_CheckM) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(g:CL_ClassGen) (k:num) (cvs:CL_ConstantVal list) (cls:num list).
       CL_classRecTysOk_CheckM ops fe g k [] cvs cls = CL_Except_ok [])
Proof
  rpt strip_tac >> Cases_on `cvs` >> Cases_on `cls` >>
  simp [Once CL_classRecTysOk_CheckM_def]
QED

Theorem CL_Cached_classRecTysOk_nil_left_CheckCM:
  !(ops:CL_CheckerOps) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(g:CL_ClassGen) (k:num) (cvs:CL_ConstantVal list) (cls:num list).
       CL_classRecTysOk_CheckCM ops fe g k [] cvs cls = CL_StateT_pure [])
Proof
  rpt strip_tac >> Cases_on `cvs` >> Cases_on `cls` >>
  simp [Once CL_classRecTysOk_CheckCM_def]
QED

(* Lean: ConLeche.Cached.classRecTysOk_short₁  Verify_Cached_GenRecC.lean:573 *)
Theorem CL_Cached_classRecTysOk_short1_CheckM:
  !(ops:CL_CheckerOps_CheckM) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(g:CL_ClassGen) (k:num) (rc:CL_RecShape) (rcs:CL_RecShape list) (cls:num list).
       CL_classRecTysOk_CheckM ops fe g k (rc :: rcs) [] cls =
         CL_Except_error (CL_CheckError_internal (CL_Str "generated recursor: recursor list")))
Proof
  rpt strip_tac >> Cases_on `cls` >> simp [Once CL_classRecTysOk_CheckM_def]
QED

Theorem CL_Cached_classRecTysOk_short1_CheckCM:
  !(ops:CL_CheckerOps) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(g:CL_ClassGen) (k:num) (rc:CL_RecShape) (rcs:CL_RecShape list) (cls:num list).
       CL_classRecTysOk_CheckCM ops fe g k (rc :: rcs) [] cls =
         CL_StateT_throw (CL_CheckError_internal (CL_Str "generated recursor: recursor list")))
Proof
  rpt strip_tac >> Cases_on `cls` >> simp [Once CL_classRecTysOk_CheckCM_def]
QED

(* Lean: ConLeche.Cached.classRecTysOk_short₂  Verify_Cached_GenRecC.lean:580 *)
Theorem CL_Cached_classRecTysOk_short2_CheckM:
  !(ops:CL_CheckerOps_CheckM) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(g:CL_ClassGen) (k:num) (rc:CL_RecShape) (rcs:CL_RecShape list) (cv:CL_ConstantVal) (cvs:CL_ConstantVal list).
       CL_classRecTysOk_CheckM ops fe g k (rc :: rcs) (cv :: cvs) [] =
         CL_Except_error (CL_CheckError_internal (CL_Str "generated recursor: recursor list")))
Proof
  simp [Once CL_classRecTysOk_CheckM_def]
QED

Theorem CL_Cached_classRecTysOk_short2_CheckCM:
  !(ops:CL_CheckerOps) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(g:CL_ClassGen) (k:num) (rc:CL_RecShape) (rcs:CL_RecShape list) (cv:CL_ConstantVal) (cvs:CL_ConstantVal list).
       CL_classRecTysOk_CheckCM ops fe g k (rc :: rcs) (cv :: cvs) [] =
         CL_StateT_throw (CL_CheckError_internal (CL_Str "generated recursor: recursor list")))
Proof
  simp [Once CL_classRecTysOk_CheckCM_def]
QED
