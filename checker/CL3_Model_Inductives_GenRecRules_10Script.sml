Theory CL3_Model_Inductives_GenRecRules_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_ExprOps CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Verify_Denote CL3_Model_Inductives_ClassRecKit_1 CL3_Model_Inductives_ClassRecKit_2
  CL3_Model_Inductives_ClassRecKit_3 CL3_Model_Inductives_ClassRecKit_4 CL3_Model_Inductives_ClassRecKit_5
  CL3_Model_Inductives_GenRecAssembly_1 CL3_Model_Inductives_GenRecAssembly_2 CL3_Model_Reading_LpDefF_1
  CL3_Model_Reading_LpDefF_2 CL3_Model_Inductives_GenRuleSyn_1 CL3_Model_Inductives_GenRuleSyn_2
  CL3_Model_Inductives_GenRuleSyn_3 CL3_Model_Inductives_GenRuleSyn_4 CL3_Model_Inductives_GenRuleSyn_5
  CL3_Model_Inductives_GenRuleSyn_6 CL3_Model_Inductives_TargetRuleData_1
  CL3_Verify_Inductives_ClassGenMinorSyn_1 CL3_Model_Inductives_GenRecRules_1
  CL3_Model_Inductives_GenRecRules_2 CL3_Model_Inductives_GenRecRules_3 CL3_Model_Inductives_GenRecRules_4
  CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_6 CL3_Model_Inductives_GenRecRules_7
  CL3_Model_Inductives_GenRecRules_8 CL3_Model_Inductives_GenRecRules_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem genIhsAV_getD_lp[local]:
  (!a. MEM a es ==> CL_Model_lpDefF ps a) ==>
  CL_Model_lpDefF ps (CL_List_getD es k CL_instInhabitedExpr)
Proof
  strip_tac >> simp [CL_List_getD_def] >> Cases_on `oEL k es` >>
  simp [CL_Option_getD_def, CL_instInhabitedExpr_def, CL_Model_lpDefF_def] >>
  first_x_assum irule >> fs [oEL_EQ_EL, MEM_EL] >> metis_tac []
QED

Theorem genIhsAV_getLastD_lp[local]:
  (!a. MEM a es ==> CL_Model_lpDefF ps a) ==>
  CL_Model_lpDefF ps (CL_Model_GenRuleSyn_getLastD es CL_instInhabitedExpr)
Proof
  strip_tac >> rw [CL_Model_GenRuleSyn_getLastD_def] >-
    simp [CL_instInhabitedExpr_def, CL_Model_lpDefF_def] >>
  first_x_assum irule >> simp [MEM_LAST_NOT_NIL]
QED

Theorem genIhsAV_mem_dropLast[local]:
  !es a. MEM a (CL_List_dropLast es) ==> MEM a es
Proof
  Induct >> simp [CL_List_dropLast_def] >> Cases_on `es` >>
  fs [CL_List_dropLast_def] >> metis_tac []
QED

Theorem genIhsAV_open_lp[local]:
  CL_Model_lpDefF ps e ==>
  (!b. MEM b (FST (CL_Option_getD (CL_Model_openLamsM n e d) ([], CL_instInhabitedExpr))) ==>
       CL_Model_lpDefF ps b) /\
  CL_Model_lpDefF ps (SND (CL_Option_getD (CL_Model_openLamsM n e d) ([], CL_instInhabitedExpr)))
Proof
  strip_tac >> Cases_on `CL_Model_openLamsM n e d` >>
  simp [CL_Option_getD_def, CL_instInhabitedExpr_def, CL_Model_lpDefF_def] >>
  PairCases_on `x` >> fs [CL_Option_getD_def] >>
  drule_then (drule_then ACCEPT_TAC) CL_Model_openLamsM_lp
QED

Theorem genIhsAV_ruleArgs_lp[local]:
  CL_Model_lpDefF ps (CL_Model_tgtRhsOf out c j) ==>
  CL_Model_lpDefF ps (CL_List_getD (CL_Model_genRuleArgs out n c j) k CL_instInhabitedExpr)
Proof
  strip_tac >> rw [CL_Model_genRuleArgs_def] >> irule genIhsAV_getD_lp >>
  Cases_on `CL_Model_openLamsM n (CL_Model_tgtRhsOf out c j) 0` >-
    (`CL_Model_lpDefF ps CL_instInhabitedExpr` by
       simp [CL_instInhabitedExpr_def, CL_Model_lpDefF_def] >>
     simp [CL_Option_getD_def] >>
     ACCEPT_TAC (MATCH_MP (Q.SPECL [`ps`, `CL_instInhabitedExpr`] CL_Model_lpDefF_getAppArgs)
       (ASSUME ``CL_Model_lpDefF ps CL_instInhabitedExpr``))) >>
  PairCases_on `x` >> simp [CL_Option_getD_def] >>
  drule_then (drule_then strip_assume_tac) CL_Model_openLamsM_lp >>
  ACCEPT_TAC (MATCH_MP (Q.SPECL [`ps`, `x1`] CL_Model_lpDefF_getAppArgs)
    (ASSUME ``CL_Model_lpDefF ps x1``))
QED

(* Lean: ConLeche.Model.genIhsAV_params  Model_Inductives_GenRecRules.lean:617 *)
Theorem CL_Model_genIhsAV_params:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (g:CL_ClassGen) (rd:CL_ClassRead) (KK:num) (c:num) (j:num) (ps:CL_Name list) (psi1:CL_Name -> num) (psi2:CL_Name -> num).
          (!(q:CL_Name). MEM q ps ==> psi1 q = psi2 q) ==>
          CL_Model_lpDefF ps (CL_Model_tgtRhsOf out c j) ==>
          CL_Model_genIhsR m env KK out g rd psi1 c j = CL_Model_genIhsR m env KK out g rd psi2 c j))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  `!d e. CL_Model_lpDefF ps e ==>
    CL_Verify_denote m env psi1 d e = CL_Verify_denote m env psi2 d e` by
    (qspec_then `L` mp_tac CL_Model_denote_params_extF >> ASM_REWRITE_TAC [] >>
     disch_then (qspecl_then [`env`, `m`] mp_tac) >> ASM_REWRITE_TAC [] >>
     disch_then (qspecl_then [`ps`, `psi1`, `psi2`] mp_tac) >> ASM_REWRITE_TAC []) >>
  `!d bs. (!b. MEM b bs ==> CL_Model_lpDefF ps b) ==>
    CL_Model_readLamBs m env psi1 d bs = CL_Model_readLamBs m env psi2 d bs` by
    (qspec_then `L` mp_tac CL_Model_readLamBs_params >> ASM_REWRITE_TAC [] >>
     disch_then (qspecl_then [`env`, `m`] mp_tac) >> ASM_REWRITE_TAC [] >>
     disch_then (qspecl_then [`ps`, `psi1`, `psi2`] mp_tac) >> ASM_REWRITE_TAC []) >>
  simp [CL_Model_genIhsR_def] >> AP_TERM_TAC >>
  simp [CL_Model_genIhdR_def] >> irule MAP_CONG >> simp [] >>
  Q.X_GEN_TAC `l` >> disch_tac >>
  qabbrev_tac `x = CL_Model_genCtorAt g rd c j` >>
  qabbrev_tac `d = LENGTH g.pre + x.nF` >>
  qabbrev_tac `p = CL_Option_getD
    (CL_Model_openLamsM
       (SND (SND (CL_List_getD (CL_ClassCtor_recs x) l (0, (0, 0)))))
       (CL_List_getD (CL_Model_genRuleArgs out d c j) (l + x.nF) CL_instInhabitedExpr) d)
    ([], CL_instInhabitedExpr)` >>
  `(!b. MEM b (FST p) ==> CL_Model_lpDefF ps b) /\
    CL_Model_lpDefF ps (SND p)` by
    (qunabbrev_tac `p` >> match_mp_tac genIhsAV_open_lp >>
     irule genIhsAV_ruleArgs_lp >> simp []) >>
  qabbrev_tac `es = DROP (LENGTH g.pre) (CL_Expr_getAppArgs (SND p))` >>
  `!a. MEM a es ==> CL_Model_lpDefF ps a` by
    (qunabbrev_tac `es` >> metis_tac [CL_Model_lpDefF_getAppArgs, MEM_DROP_IMP]) >>
  `CL_Model_lpDefF ps (CL_Model_GenRuleSyn_getLastD es CL_instInhabitedExpr)` by
    simp [genIhsAV_getLastD_lp] >>
  simp [] >> irule MAP_CONG >> simp [] >>
  metis_tac [genIhsAV_mem_dropLast]
QED
