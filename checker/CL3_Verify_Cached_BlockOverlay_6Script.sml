Theory CL3_Verify_Cached_BlockOverlay_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_CoreC CLT3_Cached_CheckerC CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
  CLT3_Kernel_Env CLT3_Cached_StateC CLT3_Kernel_FEnv CLT3_Kernel_Core CLT3_Kernel_CheckerBase
  CLT3_Cached_IndRec CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck
  CLT3_Kernel_Inductives_BlockShape CL3_Verify_Cached_KnotCongr_1 CL3_Verify_Cached_KnotCongr_2
  CL3_Verify_Cached_KnotCongr_3 CL3_Verify_Cached_KnotCongr_4 CL3_Verify_Cached_KnotCongr_5
  CL3_Verify_Cached_KnotCongr_6 CL3_Cached_CheckerC_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_DeclCheck_1 CL3_Verify_Cached_BlockOverlay_1
  CL3_Verify_Cached_BlockOverlay_2 CL3_Verify_Cached_BlockOverlay_3 CL3_Verify_Cached_BlockOverlay_4
  CL3_Verify_Cached_BlockOverlay_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.sharedOpsRuleR_congr  Verify_Cached_BlockOverlay.lean:245 *)
Theorem CL_Cached_sharedOpsRuleR_congr:
  !(mode:CL_CheckMode) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
       CL_Cached_sharedOpsRuleR mode fe1 = CL_Cached_sharedOpsRuleR mode fe2)
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`mode`, `fe1`] CL_Cached_knotI_congr) >>
  simp [] >> disch_then (mp_tac o Q.SPEC `fe2`) >> simp [] >>
  strip_tac >>
  simp [CL_Cached_sharedOpsRuleR_def, CL_Cached_sharedOpsC_def,
        CL_Cached_opI_def, CL_Cached_opW_def, CL_Cached_opB_def,
        CL_Cached_opS_def]
QED

(* Lean: ConLeche.Cached.classRecsRulesOk_classFeROvl  Verify_Cached_BlockOverlay.lean:252 *)
Theorem CL_Cached_classRecsRulesOk_classFeROvl:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    fe.ovl = [] ==>
    (!(p:CL_BlockShape) (Ms:CL_TargetMajor list) (cvGs:CL_ConstantVal list) (recCls:num list) (g:CL_ClassGen) (recOf:num -> CL_Name option).
       CL_classRecsRulesOk_CheckCM
         (CL_Cached_sharedOpsRuleR mode (CL_Cached_classFeROvl p Ms cvGs recCls fe))
         fe
         (CL_Cached_classFeROvl p Ms cvGs recCls fe)
         g
         recOf
         cvGs
         recCls =
         CL_classRecsRulesOk_CheckCM (CL_Cached_sharedOpsRuleR mode (CL_classFeR p Ms cvGs recCls fe)) fe
           (CL_classFeR p Ms cvGs recCls fe)
           g
           recOf
           cvGs
           recCls)
Proof
  rpt strip_tac >>
  qabbrev_tac `fo = CL_Cached_classFeROvl p Ms cvGs recCls fe` >>
  qabbrev_tac `fp = CL_classFeR p Ms cvGs recCls fe` >>
  `CL_FEnv_ok fo` by
    simp [Abbr`fo`, CL_Cached_classFeROvl_def, CL_FEnv_ok_overlay] >>
  `CL_FEnv_ok fp` by
    simp [Abbr`fp`, CL_classFeR_def, CL_Cached_consBlockRecsBareF_eq_pushAll,
          CL_FEnv_ok_pushAll] >>
  `CL_FEnv_findQ fo = CL_FEnv_findQ fp` by
    simp [Abbr`fo`, Abbr`fp`, CL_Cached_classFeROvl_findQ] >>
  `CL_FEnv_findTableQ fo = CL_FEnv_findTableQ fp` by
    simp [Abbr`fo`, Abbr`fp`, CL_Cached_classFeROvl_findTableQ] >>
  `fo.env = fp.env` by
    simp [Abbr`fo`, Abbr`fp`, CL_Cached_classFeROvl_env] >>
  `CL_Cached_sharedOpsRuleR mode fo = CL_Cached_sharedOpsRuleR mode fp` by
    metis_tac [CL_Cached_sharedOpsRuleR_congr] >>
  `CL_Expr_constsResolveF fo = CL_Expr_constsResolveF fp` by
    (rw [FUN_EQ_THM] >> metis_tac [CL_Cached_constsResolveF_congr]) >>
  asm_rewrite_tac [] >>
  irule CL_Cached_classRecsRulesOk_congrR_CheckCM >> asm_rewrite_tac []
QED
