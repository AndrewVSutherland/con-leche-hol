Theory CL3_Model_Inductives_BlockRecPreRun_15
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Term_Syntax CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name
  CL_Verify_Denote_IndFrame_1 CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT3_Kernel_Env
  CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit CLT_Kernel_Level
  CL_Model_OpenedCtx_1 CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core CL_Kernel_ExprOps_1
  CLT_Model_Env_EnvModel CL_Verify_Shift_2 CL_Model_Env_EnvModel_1 CLT_Model_Currency CLT_Verify_Shift
  CLT_Verify_Denote CLT_Verify_InferLeaves CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18
  CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Model_Capstone_1 CL3_Model_Tiers_1 CL3_Model_Tiers_2
  CL3_Model_Tiers_3 CL3_Model_Claims_1 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Rules_Recompose_1 CL3_Kernel_TypeChecker_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockRecTyping_1
  CL3_Model_Inductives_BlockRecTyping_2 CL3_Model_Inductives_BlockRecTyping_3
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.piConcl_univ  Model_Inductives_BlockRecPreRun.lean:1401 *)
Theorem CL_Model_piConcl_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(FF:num) (psi:CL_Name -> num) (n:num) (TT:CL_Expr) (ea:CL_Term_Term) (rds:CL_Term_Term list) (cc:CL_Term_Term) (fvs:CL_Expr list) (conclE:CL_Expr) (sty:CL_Expr) (u:CL_Level).
          CL_Expr_WScoped 0 TT ==>
          CL_Expr_looseBVarsBounded 0 TT ==>
          ea = CL_Semantics_mkPisAV rds cc ==>
          LENGTH rds = n ==>
          (!(j:num) (x:CL_Expr).
             oEL j fvs = SOME x ==>
             (?(pd:CL_Term_Term).
                oEL j rds = SOME pd /\ CL_Verify_denote (FST mpC) envC psi j (CL_Expr_fvarTypeD x) = SOME pd)) ==>
          CL_Verify_denote (FST mpC) envC psi n conclE = SOME cc ==>
          (!(rho:num -> 'V). CL_Semantics_WellDenoted L rho ea) ==>
          CL_openPisAtFvars n TT 0 = SOME (fvs, conclE) ==>
          CL_inferTypeCore CL_CheckMode_verified F envC FF n conclE = CL_Except_ok sty ==>
          CL_ensureSortCore CL_CheckMode_verified F envC FF n sty = CL_Except_ok u ==>
          (!(rho:num -> 'V).
             CL_Semantics_Sat L (REVERSE rds) rho ==>
             L.Mem (CL_Semantics_interp L rho cc) (CL_SetTheory_univ L (CL_Level_eval psi u)))))
Proof
  rpt strip_tac >>
  drule_then (drule_then strip_assume_tac) CL_Verify_openPisAtFvars_bounded >>
  drule_then (drule_then strip_assume_tac o SIMP_RULE (srw_ss()) [])
    CL_openPisAtFvars_WScoped >>
  `CL_Expr_fvarLeaves TT = []` by metis_tac [CL_Model_fvarLeaves_nil_of_wscoped_zero] >>
  `!l. MEM l (CL_Expr_fvarLeaves conclE) ==>
       MEM (CL_Expr_fvar (FST l) (SND l)) fvs` by
    (drule_then mp_tac CL_Verify_openPisAtFvars_leaves >> simp []) >>
  `CL_Expr_LeavesBounded conclE` by metis_tac [CL_Model_leavesBounded_of_openers] >>
  `!j x. oEL j fvs = SOME x ==>
       CL_Verify_denote (FST mpC) envC psi j (CL_Expr_fvarTypeD x) =
         SOME (CL_List_getD rds j CL_Term_instInhabitedTerm)` by
    (rpt strip_tac >>
     qpat_x_assum `!j x. _ ==> ?pd. _` (drule_then strip_assume_tac) >>
     simp [CLT_PreludeTheory.CL_List_getD_def, CLT_PreludeTheory.CL_Option_getD_def]) >>
  `!l. l < n ==> !sigma ys.
       CL_Semantics_SpineFit L sigma (TAKE l rds) ys ==>
       CL_Model_WellDenotedTy L (CL_Semantics_consList ys sigma)
         (CL_List_getD rds l CL_Term_instInhabitedTerm)` by
    (`TAKE n rds = rds` by metis_tac [TAKE_LENGTH_ID] >>
     `n <= LENGTH rds` by decide_tac >>
     drule_then (qspecl_then [`rds`,`cc`,`n`] mp_tac) CL_Model_prefixDoms_graded_of_tower >>
     qpat_x_assum `TAKE n rds = rds` (fn th => PURE_REWRITE_TAC [th]) >>
     `!sigma. CL_Semantics_WellDenoted L sigma (CL_Semantics_mkPisAV rds cc)` by
       metis_tac [] >>
     fs [] >> metis_tac []) >>
  `!i. i < n ==> oEL (n - 1 - i) (REVERSE rds) =
       SOME (CL_List_getD rds i CL_Term_instInhabitedTerm)` by
    (rpt strip_tac >>
     `n - 1 - i < LENGTH rds` by decide_tac >>
     `PRE (LENGTH rds - (n - 1 - i)) = i` by decide_tac >>
     simp [CLT_PreludeTheory.CL_List_getD_def, CLT_PreludeTheory.CL_Option_getD_def,
           oEL_THM, EL_REVERSE]) >>
  `!i. i < n ==> !sigma. CL_Semantics_Sat L (REVERSE rds) sigma ==>
       CL_Model_WellDenotedTy L (\j. sigma (j + (n - 1 - i) + 1))
         (CL_List_getD rds i CL_Term_instInhabitedTerm)` by
    (rpt strip_tac >>
     `oEL (n - 1 - i) (REVERSE rds) = SOME (CL_List_getD rds i CL_Term_instInhabitedTerm)` by
       metis_tac [] >>
     `CL_List_getD (REVERSE rds) (n - 1 - i) CL_Term_instInhabitedTerm =
        CL_List_getD rds i CL_Term_instInhabitedTerm` by
       (CONV_TAC (LAND_CONV (REWR_CONV CLT_PreludeTheory.CL_List_getD_def)) >>
        qpat_x_assum `oEL _ (REVERSE rds) = SOME _`
          (fn th => PURE_REWRITE_TAC [th, CLT_PreludeTheory.CL_Option_getD_def]) >> simp []) >>
     drule_then (qspecl_then [`n`,`0`,`0`,`rds`,`[]`,`[]`] mp_tac)
       CL_Model_blockRuleHokDelta_of >>
     simp [] >> disch_then (qspec_then `i` mp_tac) >>
     simp [] >> disch_then (qspec_then `sigma` mp_tac) >>
     `n - (i + 1) = n - 1 - i` by decide_tac >>
     qpat_x_assum `n - (i + 1) = _` (fn th => PURE_REWRITE_TAC [th]) >>
     qpat_x_assum `CL_List_getD (REVERSE rds) _ _ = _`
       (fn th => PURE_REWRITE_TAC [th]) >>
     simp []) >>
  `CL_Model_CtxOk L envC (FST mpC) psi n (REVERSE rds) conclE` by
    (drule_then (qspecl_then [`envC`,`FST mpC`,`psi`,`n`,`fvs`,
       `\i. CL_List_getD rds i CL_Term_instInhabitedTerm`,`REVERSE rds`,`conclE`,`n`] mp_tac)
       CL_Model_ctxOk_of_openers >>
     BETA_TAC >> impl_tac >-
       (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >|
        [metis_tac [CL_Model_EnvModel_acval_closed],
         simp [],
         drule_then mp_tac CL_openPisAtFvars_index >> simp [],
         metis_tac [CL_Expr_fvarLeaves_lt_of_wscoped]]) >>
     simp []) >>
  `CL_Model_Rules_RulesInputs L envC (FST mpC) psi` by
    metis_tac [CL_Model_Rules_RulesInputs_ofSem] >>
  `CL_Model_InferReads L envC (FST mpC) psi FF` by
    metis_tac [CL_Model_inferReads_of] >>
  `CL_Model_WhnfClaim L envC (FST mpC) psi FF /\
   CL_Model_InferClaim L envC (FST mpC) psi FF` by
    metis_tac [CL_Model_Rules_checkSoundAt] >>
  `CL_Model_SortSemAt L envC (FST mpC) psi FF` by
    metis_tac [CL_Model_sortSemAt_of_claims] >>
  drule_then assume_tac CL_ensureSortCore_inv >>
  qpat_x_assum `CL_Model_SortSemAt _ _ _ _ _`
    (qspecl_then [`n`,`conclE`,`sty`,`u`,`REVERSE rds`,`cc`] mp_tac o
     REWRITE_RULE [CL_Model_SortSemAt_def]) >>
  simp [] >> metis_tac []
QED
