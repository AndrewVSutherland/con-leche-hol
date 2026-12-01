Theory CL3_Model_Inductives_GenRecParams_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Level CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT_Kernel_Basis_Names CLT3_Kernel_Inductives_ClassRead CLT_Kernel_ExprOps
  CLT3_Kernel_ExprOps CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Kernel_CheckerBase_1
  CL3_Verify_Inductives_RecCheckRun_1 CL3_Verify_Inductives_RecCheckRun_2 CL3_Model_Inductives_GenRecParams_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality member_major_fields:
  CL_TargetMajorRun ops fe p pfvs fvs mty (M:CL_TargetMajor) ==>
  M.member = SOME t ==>
  CL_List_findIdxQ (\x. x = M.ind) (CL_BlockShape_memberNames p) = SOME t /\
  M.lvls = MAP CL_Level_param (CL_BlockShape_lps p) /\
  M.ds = TAKE p.nP fvs
Proof
  simp [Once CL_TargetMajorRun_cases] >> rpt strip_tac >> gvs []
QED

(* Lean: ConLeche.Model.genRec_memberClass  Model_Inductives_GenRecParams.lean:66 *)
Theorem CL_Model_genRec_memberClass:
  !(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    (!(c:num) (t:num).
       ((CL_List_getD (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) c CL_instInhabitedTargetMajor):CL_TargetMajor).member = SOME t ==>
       CL_List_findIdxQ (\(x:CL_Name). x = ((CL_List_getD (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) c CL_instInhabitedTargetMajor):CL_TargetMajor).ind) (CL_BlockShape_memberNames p) = SOME t /\
       ((CL_List_getD (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) c CL_instInhabitedTargetMajor):CL_TargetMajor).lvls = MAP CL_Level_param (CL_BlockShape_lps p) /\
       ((CL_List_getD (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) c CL_instInhabitedTargetMajor):CL_TargetMajor).ds = TAKE p.nP ((FST (SND (SND R))):CL_NestCtx).params)
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  `CL_FEnv_ok (CL_mkFEnv env1)` by simp [CL_FEnv_ok_mkFEnv] >>
  drule_all CL_GenRecRun_majors >> strip_tac >>
  first_assum (fn h =>
    FIRST (map (fn th => mp_tac (MATCH_MP CL_classesNfs_run th)
                         handle HOL_ERR _ => NO_TAC)
               (CONJUNCTS (REWRITE_RULE [CL_GenRecRun_def] h)))) >>
  strip_tac >>
  qabbrev_tac `Ms = FST (SND (SND (SND (SND (SND (SND (SND R)))))))` >>
  qabbrev_tac `Ms0 = FST (SND (SND (SND (SND (SND R)))))` >>
  qabbrev_tac `keys = FST (SND (SND (SND (SND R))))` >>
  Cases_on `c < LENGTH Ms` >- (
    `oEL c Ms0 = SOME (EL c Ms0)` by (simp [oEL_EQ_EL] >> decide_tac) >>
    `oEL c keys = SOME (EL c keys)` by (simp [oEL_EQ_EL] >> decide_tac) >>
    qpat_x_assum `!i key. oEL i keys = SOME key ==> _`
      (qspecl_then [`c`, `EL c keys`] mp_tac) >>
    impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
    qpat_x_assum `!i M0. oEL i Ms0 = SOME M0 ==> _`
      (qspecl_then [`c`, `EL c Ms0`] mp_tac) >>
    impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
    qpat_x_assum `oEL c Ms = SOME _` (fn h =>
      RULE_ASSUM_TAC (REWRITE_RULE [CL_List_getD_def, h, CL_Option_getD_def]) >>
      REWRITE_TAC [CL_List_getD_def, h, CL_Option_getD_def]) >>
    fs [CL_ClassMajorRun_def] >>
    `M = EL c Ms0` by metis_tac [optionTheory.SOME_11] >>
    gvs [] >>
    drule CL_targetMajorOf_run >> strip_tac >>
    drule_all member_major_fields >> simp []
  ) >>
  fs [CL_List_getD_def, CL_Option_getD_def, oEL_THM,
      CL_instInhabitedTargetMajor_def]
QED
