Theory CL3_Model_Inductives_GenRecFit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT3_Kernel_Env CLT_Semantics_WellDenoted
  CLT_Model_Env_Laws CL_Model_OpenedCtx_1 CL_Verify_InstLevels_1 CLT_Semantics_Tower_TowerKit CLT_Kernel_Level
  CLT_Kernel_ExprOps CLT_Kernel_Env CLT_SetTheory_Core CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel
  CLT_Kernel_Inductives_IotaEq CL_Verify_Level_1 CLT_Verify_Level CLT_Verify_Denote
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Verify_Denote_TeleOpen_1 CL3_Verify_Inductives_BlockRecRun_1 CL3_Verify_Inductives_BlockRecRun_2
  CL3_Model_IndStageKit_1 CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2
  CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Kernel_TypeChecker_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_IndTele_1
  CL3_Model_Inductives_StreamRecsSem_1 CL3_Model_Inductives_StreamRecsSem_2
  CL3_Model_Inductives_StreamRecsSem_3 CL3_Model_Inductives_StreamRecsSem_4
  CL3_Model_Inductives_StreamRecsSem_5 CL3_Model_Inductives_StreamRecsSem_6 CL3_Model_IndPointKit_1
  CL3_Model_IndFrame_1 CL3_Model_IndFrame_2 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_4 CL3_Model_Inductives_BlockRecPreRun_5
  CL3_Model_Inductives_BlockRecPreRun_6 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_8 CL3_Model_Inductives_BlockRecPreRun_9
  CL3_Model_Inductives_BlockRecPreRun_10 CL3_Model_Inductives_BlockRecPreRun_11
  CL3_Model_Inductives_BlockRecPreRun_12 CL3_Model_Inductives_BlockRecPreRun_13
  CL3_Model_Inductives_BlockRecPreRun_14 CL3_Model_Inductives_BlockRecPreRun_15
  CL3_Model_Inductives_BlockRecPreRun_16 CL3_Model_Inductives_BlockRecPreRun_17
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRecFit_univ  Model_Inductives_GenRecFit.lean:66 *)
Theorem CL_Model_blockRecFit_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (envC:CL_Env) (pp:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC pp rs ==>
       (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL j rs = SOME r ==>
          (!(phi:CL_Name -> num) (us:CL_Level list) (rho:num -> 'V) (ws:CL_Term_Term list) (restR:CL_Term_Term).
             LENGTH ws = CL_BlockShape_majorIdxAt pp j + 1 ==>
             CL_Model_TeleFitPA L rho
               (CL_Model_blockRecTyAV (FST mpC) envC rs (CL_Level_substFn phi (FST r).levelParams us) j)
               ws
               restR ==>
             (!(pre:CL_Expr list) (idx:CL_Expr list) (rest:CL_Expr) (body:CL_Expr) (u:CL_Level).
                CL_Expr_stripPis (CL_BlockShape_rulePrefixAt pp j)
                  (CL_Expr_instantiateLevelParams (FST r).levelParams us (FST r).type) =
                  SOME (pre, rest) ==>
                CL_Expr_stripPis (CL_BlockShape_majorIdxAt pp j - CL_BlockShape_rulePrefixAt pp j + 1) rest =
                  SOME (idx, body) ==>
                CL_motiveLevelQ pre (CL_BlockShape_majorIdxAt pp j - CL_BlockShape_rulePrefixAt pp j) body =
                  SOME u ==>
                L.Mem (CL_Semantics_interp L rho restR) (CL_SetTheory_univ L (CL_Level_eval phi u))))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt strip_tac >>
  gvs [CL_Expr_stripPis_instantiateLevelParams] >>
  rename1 ‘CL_Expr_stripPis _ (FST r).type = SOME pq’ >> PairCases_on ‘pq’ >>
  gvs [CL_Expr_stripPis_instantiateLevelParams] >>
  rename1 ‘CL_Expr_stripPis _ pq1 = SOME iq’ >> PairCases_on ‘iq’ >> gvs [] >>
  drule (CONV_RULE (DEPTH_CONV ETA_CONV) CL_Model_motiveLevelQ_instantiateLevelParams) >> strip_tac >>
  gvs [CL_Level_eval_subst] >>
  qabbrev_tac ‘psi = CL_Level_substFn phi (FST r).levelParams us’ >>
  drule_all CL_recStageG_tyGen >> strip_tac >>
  qpat_x_assum ‘CL_RecTyGen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _’ mp_tac >>
  simp [CL_RecTyGen_def, CL_ConstChecked_def] >> strip_tac >>
  ‘CL_BlockShape_rulePrefixAt pp j <= CL_BlockShape_majorIdxAt pp j’ by simp [] >>
  drule_all CL_Model_storedMotive_sort >> strip_tac >>
  ‘FST (SND (SND (SND x))) = CL_Expr_sort u0’ by (rpt (qpat_x_assum ‘CL_inferTypeCore _ _ _ _ _ (FST (SND x)) = _’ mp_tac) >> simp []) >>
  qpat_x_assum ‘FST (SND (SND (SND x))) = _’ (fn th => fs [th]) >>
  imp_res_tac CL_Model_ensureSortCore_sort_eq >> rpt BasicProvers.VAR_EQ_TAC >>
  qpat_x_assum ‘CL_SetTheory L’ (fn th => assume_tac th >>
    mp_tac (MATCH_MP CL_Model_recStage_tyPis th)) >>
  disch_then drule >> disch_then drule >> disch_then drule >> disch_then drule >>
  disch_then (qspec_then ‘psi’ strip_assume_tac) >>
  qabbrev_tac ‘rds = CL_Model_blockRecRdsAV (FST mpC) envC pp rs psi j’ >>
  qabbrev_tac ‘cc = CL_Model_blockRecConclAV (FST mpC) envC pp rs psi j’ >>
  ‘CL_Model_PiTeleAV (LENGTH rds) (CL_Semantics_mkPisAV rds cc) (REVERSE rds) cc’
    by (irule CL_Model_piTeleAV_of_stripPisAV >> simp [CL_Model_stripPisAV_mkPisAV]) >>
  ‘LENGTH ws = LENGTH rds’ by simp [Abbr ‘rds’] >>
  ‘CL_Model_TeleFitPA L rho (CL_Semantics_mkPisAV rds cc) ws restR’
    by (qpat_x_assum ‘CL_Model_blockRecTyAV _ _ _ _ _ = _’ (fn th => fs [GSYM th])) >>
  qpat_x_assum ‘CL_SetTheory L’ (fn th => assume_tac th >>
    drule_then (drule_then (drule_then assume_tac)) (MATCH_MP CL_Model_teleFitPA_rest_eq th) >>
    drule_then (drule_then (drule_then assume_tac)) (MATCH_MP CL_Model_teleFitPA_to_chain th) >>
    assume_tac (MATCH_MP CL_Model_interp_instSeq th) >>
    assume_tac (MATCH_MP CL_Model_blockRecConcl_univ th)) >>
  qpat_x_assum ‘CL_SetTheory L’ (fn th => assume_tac th >>
    drule_then (drule_then (drule_then assume_tac)) (MATCH_MP CL_Model_sat_of_tower th)) >>
  ‘LENGTH rds - 1 = LENGTH ws - 1’ by simp [] >>
  qpat_x_assum ‘restR = _’ SUBST1_TAC >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum ‘!ws e rho. CL_Semantics_interp _ _ _ = _’ (fn th => rewrite_tac [th]) >>
  qunabbrev_tac ‘rds’ >> qunabbrev_tac ‘cc’ >>
  qpat_x_assum ‘!envC mpC. _’ (drule_then (drule_then (drule_then (drule_then
    (qspecl_then [‘psi’,‘FST x’,‘FST (SND x)’,‘CL_Expr_sort u’,‘u’] mp_tac))))) >>
  disch_then irule >> rpt conj_tac >> first_assum ACCEPT_TAC
QED
