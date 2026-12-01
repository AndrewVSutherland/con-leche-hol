Theory CL3_Verify_Cached_IndTailC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_Inductives_RecCheck CLT3_Cached_IndTail CLT3_Cached_ExprOpsC CLT_Kernel_Env
  CLT3_Kernel_Inductives_SumInstall CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Name CLT_Kernel_ExprOps
  CLT3_Cached_CoreC CLT3_Kernel_Error CLT3_Kernel_Name CLT3_Kernel_Env CLT3_Kernel_FEnv CLT3_Cached_CheckerC
  CLT3_Kernel_Core CLT3_Kernel_ExprOps CL_Kernel_ExprOps_1 CLT3_Kernel_CheckerBase CLT3_Cached_StateC CLT_Kernel_CoreDefs
  CLT3_Cached_IndPass CLT_Kernel_Level CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Cached_IndWalksC_1
  CL3_Verify_Cached_IndWalksC_2 CL3_Kernel_Inductives_StreamRecs_1 CL3_Verify_Cached_OpsC_1
  CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5
  CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9
  CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13
  CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17
  CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20 CL3_Kernel_CheckerBase_1
  CL3_Kernel_DeclCheck_1 CL3_Verify_Cached_GuardsC_1 CL3_Verify_Cached_GuardsC_2 CL3_Verify_Cached_GuardsC_3
  CL3_Verify_Cached_GuardsC_4 CL3_Verify_Cached_GuardsC_5 CL3_Verify_Cached_IndRecC_1
  CL3_Verify_Cached_IndRecC_2 CL3_Verify_Cached_IndRecC_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.auxRuleFireC_eq  Verify_Cached_IndTailC.lean:32 *)
Theorem CL_Cached_auxRuleFireC_eq:
  !(M:CL_TargetMajor) (rP:num). CL_Cached_auxRuleFireC M rP = CL_auxRuleFire M rP
Proof
  simp [CL_Cached_auxRuleFireC_def, CL_auxRuleFire_def,
        MAP_EQ_f, CL_Expr_abstractPrefixC_eq]
QED

(* Lean: ConLeche.Cached.generatedRulesC_eq  Verify_Cached_IndTailC.lean:37 *)
Theorem CL_Cached_generatedRulesC_eq:
  !(rP:num) (M:CL_TargetMajor) (rhss:CL_Expr list).
    CL_Cached_generatedRulesC rP M rhss = CL_generatedRules rP M rhss
Proof
  simp [CL_Cached_generatedRulesC_def, CL_generatedRules_def, CL_Cached_auxRuleFireC_eq]
QED

(* Lean: ConLeche.Cached.blockRecInfosTC_eq  Verify_Cached_IndTailC.lean:42 *)
Theorem CL_Cached_blockRecInfosTC_eq:
  !(p:CL_BlockShape) (m:num) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
    CL_Cached_blockRecInfosTC p m out = CL_blockRecInfosTF p m out
Proof
  gen_tac >> Induct_on ‘out’ >-
    simp [CL_Cached_blockRecInfosTC_def, CL_blockRecInfosTF_def] >>
  gen_tac >> PairCases_on ‘h’ >>
  simp [CL_Cached_blockRecInfosTC_def, CL_blockRecInfosTF_def,
        CL_Cached_generatedRulesC_eq]
QED

(* Lean: ConLeche.Cached.generatedFireC_eq  Verify_Cached_IndTailC.lean:48 *)
Theorem CL_Cached_generatedFireC_eq:
  !(M:CL_TargetMajor) (rP:num). CL_Cached_generatedFireC M rP = CL_generatedFire M rP
Proof
  simp [CL_Cached_generatedFireC_def, CL_generatedFire_def, CL_Cached_auxRuleFireC_eq]
QED

(* Lean: ConLeche.Cached.streamNestedOkC_eq  Verify_Cached_IndTailC.lean:55 *)
Theorem CL_Cached_streamNestedOkC_eq:
  !(ty:CL_Expr) (mI:num) (rP:num) (f:CL_RecRuleFire).
    CL_Cached_streamNestedOkC ty mI rP f <=> CL_streamNestedOk ty mI rP f
Proof
  rpt gen_tac >> Cases_on ‘f’ >>
  simp [CL_Cached_streamNestedOkC_def, CL_streamNestedOk_def,
        CL_Expr_getAppArgsC_spec, CL_Expr_liftLooseBVarsC_spec] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> REFL_TAC
QED

(* The specification and cached definitions use equal copies of fvarTypeD. *)
Theorem indTail_fvarTypeD_eq[local]:
  !e. CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD e = CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD e
Proof
  Cases >> simp [CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def,
                 CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.Cached.recDomsAtC_eq  Verify_Cached_IndTailC.lean:61 *)
Theorem CL_Cached_recDomsAtC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rec:CL_Name) (sfvs:CL_Expr list) (gfvs:CL_Expr list) (j:num) (k:num).
       CL_Cached_recDomsAtC mode fe rec sfvs gfvs j k =
         CL_recDomsAt_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env rec sfvs gfvs j k)
Proof
  rpt gen_tac >> strip_tac >> ntac 3 gen_tac >> Induct_on ‘k’ >>
  simp [CL_Cached_recDomsAtC_def, CL_recDomsAt_CheckCM_def] >>
  simp [CL_Cached_sharedOpsC_def, CL_Cached_opB_def, indTail_fvarTypeD_eq]
QED

(* Lean: ConLeche.Cached.recTyOpenedC_eq  Verify_Cached_IndTailC.lean:69 *)
Theorem CL_Cached_recTyOpenedC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rec:CL_Name) (n:num) (a:(CL_Expr list # CL_Expr) option) (b:(CL_Expr list # CL_Expr) option).
       CL_Cached_recTyOpenedC mode fe rec n a b =
         CL_recTyOpened_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env rec n a b)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  Cases_on ‘a’ >> Cases_on ‘b’ >>
  simp [CL_Cached_recTyOpenedC_def, CL_recTyOpened_CheckCM_def] >>
  rename1 ‘CL_Cached_recTyOpenedC _ _ _ _ (SOME sp) (SOME gp) = _’ >>
  PairCases_on ‘sp’ >> PairCases_on ‘gp’ >>
  simp [CL_Cached_recTyOpenedC_def, CL_recTyOpened_CheckCM_def,
        CL_Cached_recDomsAtC_eq] >>
  simp [CL_Cached_sharedOpsC_def, CL_Cached_opB_def]
QED

(* Lean: ConLeche.Cached.recTyCheckC_eq  Verify_Cached_IndTailC.lean:77 *)
Theorem CL_Cached_recTyCheckC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rec:CL_Name) (lps:CL_Name list) (n:num) (s:CL_Expr) (g:CL_Expr).
       CL_Cached_recTyCheckC mode fe rec lps n s g =
         CL_recTyCheck_CheckCM (CL_Cached_sharedOpsC mode fe) fe rec lps n s g)
Proof
  rpt gen_tac >> strip_tac >>
  simp [CL_Cached_recTyCheckC_def, CL_recTyCheck_CheckCM_def,
        CL_Expr_allLevelParamsDefinedC_spec, CL_Cached_constsResolveFC_spec,
        CL_Cached_unresolvedConstsErrorLC_true, CL_Cached_openPisAtFvarsC_eq,
        CL_Cached_recTyOpenedC_eq] >>
  simp [CL_Cached_sharedOpsC_def, CL_Cached_opI_def, CL_Cached_opS_def]
QED

(* Lean: ConLeche.Cached.ruleAgreeC_eq  Verify_Cached_IndTailC.lean:83 *)
Theorem CL_Cached_ruleAgreeC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rec:CL_Name) (ctor:CL_Name) (lps:CL_Name list) (s:CL_Expr) (g:CL_Expr).
       CL_Cached_ruleAgreeC mode fe rec ctor lps s g =
         CL_ruleAgree_CheckCM (CL_Cached_sharedOpsC mode fe) fe rec ctor lps s g)
Proof
  rpt gen_tac >> strip_tac >>
  simp [CL_Cached_ruleAgreeC_def, CL_ruleAgree_CheckCM_def,
        CL_Expr_allLevelParamsDefinedC_spec, CL_Cached_constsResolveFC_spec,
        CL_Cached_unresolvedConstsErrorLC_true, CL_Cached_sharedOpsC_def,
        CL_Cached_opI_def, CL_Cached_opB_def]
QED

(* Lean: ConLeche.Cached.streamRulesShapeC_eq  Verify_Cached_IndTailC.lean:89 *)
Theorem CL_Cached_streamRulesShapeC_eq:
  !(rec:CL_Name) (rs:CL_RecRule list) (cs:(CL_ConstantVal # num) list).
    CL_Cached_streamRulesShapeC rec rs cs = CL_streamRulesShape_CheckCM rec rs cs
Proof
  gen_tac >> Induct_on ‘rs’ >> Cases_on ‘cs’ >>
  simp [CL_Cached_streamRulesShapeC_def, CL_streamRulesShape_CheckCM_def]
QED

(* Lean: ConLeche.Cached.streamRulesCheckC_eq  Verify_Cached_IndTailC.lean:97 *)
Theorem CL_Cached_streamRulesCheckC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rec:CL_Name) (lps:CL_Name list) (rP:num) (rs:CL_RecRule list) (gs:CL_Expr list).
       CL_Cached_streamRulesCheckC mode fe rec lps rP rs gs =
         CL_streamRulesCheck_CheckCM (CL_Cached_sharedOpsC mode fe) fe rec lps rP rs gs)
Proof
  rpt gen_tac >> strip_tac >> ntac 3 gen_tac >>
  Induct_on ‘rs’ >> Cases_on ‘gs’ >>
  simp [CL_Cached_streamRulesCheckC_def, CL_streamRulesCheck_CheckCM_def,
        CL_Cached_ruleAgreeC_eq]
QED

(* Lean: ConLeche.Cached.streamRecCompareC_eq  Verify_Cached_IndTailC.lean:107 *)
Theorem CL_Cached_streamRecCompareC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rc:CL_RecShape) (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       CL_Cached_streamRecCompareC mode fe rc g =
         CL_streamRecCompare_CheckCM (CL_Cached_sharedOpsC mode fe) fe rc g)
Proof
  rpt gen_tac >> strip_tac >>
  simp [CL_Cached_streamRecCompareC_def, CL_streamRecCompare_CheckCM_def,
        CL_Cached_recTyCheckC_eq, CL_Cached_streamRulesCheckC_eq]
QED

(* Lean: ConLeche.Cached.streamRecCheckC_eq  Verify_Cached_IndTailC.lean:112 *)
Theorem CL_Cached_streamRecCheckC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rc:CL_RecShape) (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       CL_Cached_streamRecCheckC mode fe rc g =
         CL_streamRecCheck_CheckCM (CL_Cached_sharedOpsC mode fe) fe rc g)
Proof
  rpt gen_tac >> strip_tac >>
  simp [CL_Cached_streamRecCheckC_def, CL_streamRecCheck_CheckCM_def,
        CL_Cached_streamRulesShapeC_eq, CL_Cached_streamNestedOkC_eq,
        CL_Cached_generatedFireC_eq, CL_Cached_streamRecCompareC_eq]
QED

(* Lean: ConLeche.Cached.streamRecsCheckC_eq  Verify_Cached_IndTailC.lean:118 *)
Theorem CL_Cached_streamRecsCheckC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(recs:CL_RecShape list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
       CL_Cached_streamRecsCheckC mode fe recs out =
         CL_streamRecsCheck_CheckCM (CL_Cached_sharedOpsC mode fe) fe recs out)
Proof
  rpt gen_tac >> strip_tac >> Induct_on ‘recs’ >> Cases_on ‘out’ >>
  simp [CL_Cached_streamRecsCheckC_def, CL_streamRecsCheck_CheckCM_def,
        CL_Cached_streamRecCheckC_eq]
QED
