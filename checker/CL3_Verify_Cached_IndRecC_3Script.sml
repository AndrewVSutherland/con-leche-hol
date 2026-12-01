Theory CL3_Verify_Cached_IndRecC_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_Name
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Env CLT3_Cached_IndRec CLT3_Kernel_FEnv CLT3_Kernel_CheckerBase
  CLT_Kernel_Env CLT3_Cached_StateC CLT3_Kernel_Inductives_RecCheck CLT3_Cached_IndPass CLT3_Cached_CheckerC
  CLT3_Kernel_Inductives_BlockShape CL3_Kernel_Inductives_GenRec_1 CL3_Cached_CheckerC_1
  CL3_Verify_Cached_WalkersC_1 CL3_Kernel_DeclCheck_1 CL3_Verify_Cached_IndRecC_1 CL3_Verify_Cached_IndRecC_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.classRulesOkC_eq  Verify_Cached_IndRecC.lean:224 *)
Theorem CL_Cached_classRulesOkC_eq:
  !(mode:CL_CheckMode) (feT:CL_FEnv).
    CL_FEnv_ok feT ==>
    (!(feR:CL_FEnv).
       CL_FEnv_ok feR ==>
       (!(g:CL_ClassGen) (recOf:num -> CL_Name option) (cvR:CL_ConstantVal) (c:num) (xs:CL_ClassCtor list).
          CL_Cached_classRulesOkC mode feT feR g recOf cvR c xs =
            CL_classRulesOk_CheckCM (CL_Cached_sharedOpsRuleR mode feR) feT feR g recOf cvR c xs))
Proof
  rpt strip_tac >> Induct_on `xs` >>
  simp [CL_Cached_classRulesOkC_def, CL_classRulesOk_CheckCM_def,
        CL_classRuleOk_CheckCM_def, CL_Cached_classGenRuleC_eq,
        CL_Cached_classRuleCheckC_eq, CL_StateT_bind_assoc, CL_StateT_bind_pure]
QED

(* Lean: ConLeche.Cached.classRecsRulesOkC_eq  Verify_Cached_IndRecC.lean:233 *)
Theorem CL_Cached_classRecsRulesOkC_eq:
  !(mode:CL_CheckMode) (feT:CL_FEnv).
    CL_FEnv_ok feT ==>
    (!(feR:CL_FEnv).
       CL_FEnv_ok feR ==>
       (!(g:CL_ClassGen) (recOf:num -> CL_Name option) (cvs:CL_ConstantVal list) (cs:num list).
          CL_Cached_classRecsRulesOkC mode feT feR g recOf cvs cs =
            CL_classRecsRulesOk_CheckCM (CL_Cached_sharedOpsRuleR mode feR) feT feR g recOf cvs cs))
Proof
  rpt strip_tac >> qid_spec_tac `cs` >> Induct_on `cvs` >>
  Cases_on `cs` >>
  simp [CL_Cached_classRecsRulesOkC_def, CL_classRecsRulesOk_CheckCM_def,
        CL_Cached_classRulesOkC_eq]
QED

(* Lean: ConLeche.Cached.classStreamRecsC_eq  Verify_Cached_IndRecC.lean:243 *)
Theorem CL_Cached_classStreamRecsC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rcs:CL_RecShape list).
       CL_Cached_classStreamRecsC mode fe rcs =
         CL_classStreamRecs_CheckCM (CL_Cached_sharedOpsC mode fe) fe rcs)
Proof
  rpt strip_tac >> Induct_on `rcs` >>
  simp [CL_Cached_classStreamRecsC_def, CL_classStreamRecs_CheckCM_def,
        CL_Cached_checkConstantValC_eq]
QED
