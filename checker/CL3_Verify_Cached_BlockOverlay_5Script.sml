Theory CL3_Verify_Cached_BlockOverlay_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape CLT3_Cached_IndRec
  CLT3_Kernel_Inductives_RecCheck CLT3_Cached_CoreC CLT3_Cached_CheckerC CLT_Kernel_Expr CLT3_Kernel_Env
  CLT3_Kernel_Core CLT3_Kernel_CheckerBase CLT3_Cached_StateC CLT_Kernel_Basis_Names CLT3_Kernel_Error
  CLT_Kernel_CoreDefs CLT3_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Level CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_GenRec CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Cached_KnotCongr_1
  CL3_Verify_Cached_KnotCongr_2 CL3_Verify_Cached_KnotCongr_3 CL3_Verify_Cached_KnotCongr_4
  CL3_Verify_Cached_KnotCongr_5 CL3_Verify_Cached_KnotCongr_6 CL3_Kernel_DeclCheck_1
  CL3_Kernel_Inductives_StreamRecs_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Cached_BlockOverlay_1 CL3_Verify_Cached_BlockOverlay_2 CL3_Verify_Cached_BlockOverlay_3
  CL3_Verify_Cached_BlockOverlay_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.find?_overlay_pushAll  Verify_Cached_BlockOverlay.lean:97 *)
Theorem CL_Cached_findQ_overlay_pushAll:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    fe.ovl = [] ==>
    (!(cis:CL_ConstantInfo list).
       CL_FEnv_findQ (CL_FEnv_overlay fe (REVERSE cis)) = CL_FEnv_findQ (CL_FEnv_pushAll cis fe))
Proof
  rw [FUN_EQ_THM] >>
  mp_tac (Q.SPECL [‘cis’, ‘fe’] CL_Cached_pushAll_shape) >>
  simp [CL_Cached_findQ_overlay_bnd]
QED

(* Lean: ConLeche.Cached.env_overlay_pushAll  Verify_Cached_BlockOverlay.lean:104 *)
Theorem CL_Cached_env_overlay_pushAll:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    fe.ovl = [] ==>
    (!(cis:CL_ConstantInfo list). (CL_FEnv_overlay fe (REVERSE cis)).env = (CL_FEnv_pushAll cis fe).env)
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [‘cis’, ‘fe’] CL_Cached_pushAll_shape) >>
  simp [CL_FEnv_overlay_def, CL_FEnv_ofParts_def]
QED

(* Lean: ConLeche.Cached.consBlockRecsBareF_eq_pushAll  Verify_Cached_BlockOverlay.lean:112 *)
Theorem CL_Cached_consBlockRecsBareF_eq_pushAll:
  !(p:CL_BlockShape) (m:num) (rs:(CL_ConstantVal # num) list) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    CL_consBlockRecsBareF p m rs fe = CL_FEnv_pushAll (CL_Cached_blockRecInfosBare p m rs) fe
Proof
  gen_tac >> Induct_on ‘rs’ >- simp [CL_consBlockRecsBareF_def, CL_Cached_blockRecInfosBare_def, CL_FEnv_pushAll_def] >>
  rpt strip_tac >> rename1 ‘CL_consBlockRecsBareF _ _ (a :: _) _ = _’ >>
  PairCases_on ‘a’ >> simp [CL_consBlockRecsBareF_def, CL_Cached_blockRecInfosBare_def,
    CL_FEnv_pushAll_def, CL_FEnv_ok_push]
QED

(* Lean: ConLeche.Cached.classFeROvl_find?  Verify_Cached_BlockOverlay.lean:120 *)
Theorem CL_Cached_classFeROvl_findQ:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    fe.ovl = [] ==>
    (!(p:CL_BlockShape) (Ms:CL_TargetMajor list) (cvGs:CL_ConstantVal list) (recCls:num list).
       CL_FEnv_findQ (CL_Cached_classFeROvl p Ms cvGs recCls fe) =
         CL_FEnv_findQ (CL_classFeR p Ms cvGs recCls fe))
Proof
  rw [CL_Cached_classFeROvl_def, CL_classFeR_def,
      CL_Cached_consBlockRecsBareF_eq_pushAll, CL_Cached_findQ_overlay_pushAll]
QED

(* Lean: ConLeche.Cached.findTable?_overlay_pushAll  Verify_Cached_BlockOverlay.lean:126 *)
Theorem CL_Cached_findTableQ_overlay_pushAll:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    fe.ovl = [] ==>
    (!(cis:CL_ConstantInfo list).
       CL_FEnv_findTableQ (CL_FEnv_overlay fe (REVERSE cis)) = CL_FEnv_findTableQ (CL_FEnv_pushAll cis fe))
Proof
  rpt strip_tac >>
  simp [FUN_EQ_THM, CL_FEnv_findTableQ_def, CL_Cached_findQ_overlay_pushAll,
        CL_Cached_FEnv_rawTableQ_pushAll] >>
  simp [CL_FEnv_rawTableQ_def, CL_FEnv_overlay_def, CL_FEnv_ofParts_def]
QED

(* Lean: ConLeche.Cached.classFeROvl_rawTable?  Verify_Cached_BlockOverlay.lean:134 *)
Theorem CL_Cached_classFeROvl_rawTableQ:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (Ms:CL_TargetMajor list) (cvGs:CL_ConstantVal list) (recCls:num list).
       CL_FEnv_rawTableQ (CL_Cached_classFeROvl p Ms cvGs recCls fe) =
         CL_FEnv_rawTableQ (CL_classFeR p Ms cvGs recCls fe))
Proof
  rw [CL_Cached_classFeROvl_def, CL_classFeR_def,
      CL_Cached_consBlockRecsBareF_eq_pushAll, CL_Cached_FEnv_rawTableQ_pushAll] >>
  simp [FUN_EQ_THM, CL_FEnv_rawTableQ_def, CL_FEnv_overlay_def, CL_FEnv_ofParts_def]
QED

(* Lean: ConLeche.Cached.classFeROvl_findTable?  Verify_Cached_BlockOverlay.lean:142 *)
Theorem CL_Cached_classFeROvl_findTableQ:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    fe.ovl = [] ==>
    (!(p:CL_BlockShape) (Ms:CL_TargetMajor list) (cvGs:CL_ConstantVal list) (recCls:num list).
       CL_FEnv_findTableQ (CL_Cached_classFeROvl p Ms cvGs recCls fe) =
         CL_FEnv_findTableQ (CL_classFeR p Ms cvGs recCls fe))
Proof
  rw [FUN_EQ_THM, CL_FEnv_findTableQ_def,
      CL_Cached_classFeROvl_findQ, CL_Cached_classFeROvl_rawTableQ]
QED

(* Lean: ConLeche.Cached.classFeROvl_env  Verify_Cached_BlockOverlay.lean:150 *)
Theorem CL_Cached_classFeROvl_env:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    fe.ovl = [] ==>
    (!(p:CL_BlockShape) (Ms:CL_TargetMajor list) (cvGs:CL_ConstantVal list) (recCls:num list).
       (CL_Cached_classFeROvl p Ms cvGs recCls fe).env = (CL_classFeR p Ms cvGs recCls fe).env)
Proof
  rw [CL_Cached_classFeROvl_def, CL_classFeR_def,
      CL_Cached_consBlockRecsBareF_eq_pushAll, CL_Cached_env_overlay_pushAll]
QED

(* Lean: ConLeche.Cached.sharedOpsC_congr  Verify_Cached_BlockOverlay.lean:156 *)
Theorem CL_Cached_sharedOpsC_congr:
  !(mode:CL_CheckMode) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
       CL_Cached_sharedOpsC mode fe1 = CL_Cached_sharedOpsC mode fe2)
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [‘mode’, ‘fe1’] CL_Cached_knotI_congr) >> simp [] >>
  disch_then (qspec_then ‘fe2’ mp_tac) >> simp [] >> strip_tac >>
  simp [CL_Cached_sharedOpsC_def, CL_Cached_opI_def, CL_Cached_opW_def,
        CL_Cached_opB_def, CL_Cached_opS_def]
QED

(* Lean: ConLeche.Cached.constsResolveF_congr  Verify_Cached_BlockOverlay.lean:163 *)
Theorem CL_Cached_constsResolveF_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       (!(e:CL_Expr). CL_Expr_constsResolveF fe1 e <=> CL_Expr_constsResolveF fe2 e))
Proof
  gen_tac >> disch_tac >> gen_tac >> ntac 2 disch_tac >>
  Induct >> simp [CL_Expr_constsResolveF_def] >>
  rpt gen_tac >> rename1 ‘CL_Expr_constsResolveF _ (CL_Expr_lit l)’ >>
  Cases_on ‘l’ >> simp [CL_Expr_constsResolveF_def]
QED

(* Lean: ConLeche.Cached.streamRecsCheck_congr  Verify_Cached_BlockOverlay.lean:179 *)
Theorem CL_Cached_streamRecsCheck_congr_CheckCM:
  !(ops:CL_CheckerOps) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       fe1.env = fe2.env ==>
       CL_streamRecsCheck_CheckCM ops fe1 = CL_streamRecsCheck_CheckCM ops fe2)
Proof
  rpt strip_tac >>
  ‘CL_Expr_constsResolveF fe1 = CL_Expr_constsResolveF fe2’ by
    simp [FUN_EQ_THM, CL_Cached_constsResolveF_congr] >>
  ‘!rec lps rP rs gs. CL_streamRulesCheck_CheckCM ops fe1 rec lps rP rs gs =
                    CL_streamRulesCheck_CheckCM ops fe2 rec lps rP rs gs’ by
    (ntac 3 gen_tac >> Induct_on ‘rs’ >> rpt gen_tac >>
     rename1 ‘CL_streamRulesCheck_CheckCM _ _ _ _ _ _ out = _’ >> Cases_on ‘out’ >>
     simp [CL_streamRulesCheck_CheckCM_def, CL_ruleAgree_CheckCM_def]) >>
  simp [Once FUN_EQ_THM] >> Induct >> simp [Once FUN_EQ_THM] >> rpt gen_tac >>
  rename1 ‘CL_streamRecsCheck_CheckCM _ _ _ out = _’ >>
  Cases_on ‘out’ >>
  simp [CL_streamRecsCheck_CheckCM_def, CL_streamRecCheck_CheckCM_def,
        CL_streamRecCompare_CheckCM_def, CL_recTyCheck_CheckCM_def]
QED

(* Lean: ConLeche.Cached.classRuleOk_congrR  Verify_Cached_BlockOverlay.lean:213 *)
Theorem CL_Cached_classRuleOk_congrR_CheckM:
  !(ops:CL_CheckerOps_CheckM) (feT:CL_FEnv).
    CL_FEnv_ok feT ==>
    (!(feR1:CL_FEnv).
       CL_FEnv_ok feR1 ==>
       (!(feR2:CL_FEnv).
          CL_FEnv_ok feR2 ==>
          CL_Expr_constsResolveF feR1 = CL_Expr_constsResolveF feR2 ==>
          feR1.env = feR2.env ==>
          (!(cvR:CL_ConstantVal) (n:num) (gen:CL_Expr).
             CL_classRuleOk_CheckM ops feT feR1 cvR n gen = CL_classRuleOk_CheckM ops feT feR2 cvR n gen)))
Proof
  rw [CL_classRuleOk_CheckM_def, CL_classRuleCheck_CheckM_def]
QED

Theorem CL_Cached_classRuleOk_congrR_CheckCM:
  !(ops:CL_CheckerOps) (feT:CL_FEnv).
    CL_FEnv_ok feT ==>
    (!(feR1:CL_FEnv).
       CL_FEnv_ok feR1 ==>
       (!(feR2:CL_FEnv).
          CL_FEnv_ok feR2 ==>
          CL_Expr_constsResolveF feR1 = CL_Expr_constsResolveF feR2 ==>
          feR1.env = feR2.env ==>
          (!(cvR:CL_ConstantVal) (n:num) (gen:CL_Expr).
             CL_classRuleOk_CheckCM ops feT feR1 cvR n gen = CL_classRuleOk_CheckCM ops feT feR2 cvR n gen)))
Proof
  rw [CL_classRuleOk_CheckCM_def, CL_classRuleCheck_CheckCM_def]
QED

(* Lean: ConLeche.Cached.classRulesOk_congrR  Verify_Cached_BlockOverlay.lean:219 *)
Theorem CL_Cached_classRulesOk_congrR_CheckM:
  !(ops:CL_CheckerOps_CheckM) (feT:CL_FEnv).
    CL_FEnv_ok feT ==>
    (!(feR1:CL_FEnv).
       CL_FEnv_ok feR1 ==>
       (!(feR2:CL_FEnv).
          CL_FEnv_ok feR2 ==>
          CL_Expr_constsResolveF feR1 = CL_Expr_constsResolveF feR2 ==>
          feR1.env = feR2.env ==>
          (!(g:CL_ClassGen) (recOf:num -> CL_Name option) (cvR:CL_ConstantVal) (c:num) (xs:CL_ClassCtor list).
             CL_classRulesOk_CheckM ops feT feR1 g recOf cvR c xs =
               CL_classRulesOk_CheckM ops feT feR2 g recOf cvR c xs)))
Proof
  ntac 2 gen_tac >> disch_tac >> gen_tac >> disch_tac >> gen_tac >>
  ntac 3 disch_tac >> ntac 4 gen_tac >>
  ‘!n gen. CL_classRuleOk_CheckM ops feT feR1 cvR n gen =
           CL_classRuleOk_CheckM ops feT feR2 cvR n gen’ by
    metis_tac [CL_Cached_classRuleOk_congrR_CheckM] >>
  Induct >> simp [CL_classRulesOk_CheckM_def]
QED

Theorem CL_Cached_classRulesOk_congrR_CheckCM:
  !(ops:CL_CheckerOps) (feT:CL_FEnv).
    CL_FEnv_ok feT ==>
    (!(feR1:CL_FEnv).
       CL_FEnv_ok feR1 ==>
       (!(feR2:CL_FEnv).
          CL_FEnv_ok feR2 ==>
          CL_Expr_constsResolveF feR1 = CL_Expr_constsResolveF feR2 ==>
          feR1.env = feR2.env ==>
          (!(g:CL_ClassGen) (recOf:num -> CL_Name option) (cvR:CL_ConstantVal) (c:num) (xs:CL_ClassCtor list).
             CL_classRulesOk_CheckCM ops feT feR1 g recOf cvR c xs =
               CL_classRulesOk_CheckCM ops feT feR2 g recOf cvR c xs)))
Proof
  ntac 2 gen_tac >> disch_tac >> gen_tac >> disch_tac >> gen_tac >>
  ntac 3 disch_tac >> ntac 4 gen_tac >>
  ‘!n gen. CL_classRuleOk_CheckCM ops feT feR1 cvR n gen =
           CL_classRuleOk_CheckCM ops feT feR2 cvR n gen’ by
    metis_tac [CL_Cached_classRuleOk_congrR_CheckCM] >>
  Induct >> simp [CL_classRulesOk_CheckCM_def]
QED

(* Lean: ConLeche.Cached.classRecsRulesOk_congrR  Verify_Cached_BlockOverlay.lean:229 *)
Theorem CL_Cached_classRecsRulesOk_congrR_CheckCM:
  !(ops:CL_CheckerOps) (feT:CL_FEnv).
    CL_FEnv_ok feT ==>
    (!(feR1:CL_FEnv).
       CL_FEnv_ok feR1 ==>
       (!(feR2:CL_FEnv).
          CL_FEnv_ok feR2 ==>
          CL_Expr_constsResolveF feR1 = CL_Expr_constsResolveF feR2 ==>
          feR1.env = feR2.env ==>
          (!(g:CL_ClassGen) (recOf:num -> CL_Name option) (cvs:CL_ConstantVal list) (cs:num list).
             CL_classRecsRulesOk_CheckCM ops feT feR1 g recOf cvs cs =
               CL_classRecsRulesOk_CheckCM ops feT feR2 g recOf cvs cs)))
Proof
  ntac 2 gen_tac >> disch_tac >> gen_tac >> disch_tac >> gen_tac >>
  ntac 3 disch_tac >> ntac 2 gen_tac >>
  ‘!cv c xs. CL_classRulesOk_CheckCM ops feT feR1 g recOf cv c xs =
             CL_classRulesOk_CheckCM ops feT feR2 g recOf cv c xs’ by
    metis_tac [CL_Cached_classRulesOk_congrR_CheckCM] >>
  Induct_on ‘cvs’ >> rpt gen_tac >>
  rename1 ‘CL_classRecsRulesOk_CheckCM _ _ _ _ _ _ cs = _’ >>
  Cases_on ‘cs’ >> simp [CL_classRecsRulesOk_CheckCM_def]
QED
