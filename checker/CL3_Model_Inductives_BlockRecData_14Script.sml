Theory CL3_Model_Inductives_BlockRecData_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT_Semantics_WellDenoted
  CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Level CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CLT3_Kernel_Inductives_BlockShape CLT_Verify_Level
  CLT_Verify_Denote CLT3_Kernel_CoreDefs CLT_Semantics_Tower_TowerKit CL_Kernel_ExprOps_1
  CL3_Verify_Extend_Recs_1 CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2
  CL3_Verify_Inductives_RecStage_3 CL3_Kernel_Inductives_BlockInstall_1 CL3_Model_Inductives_BlockRecAssembly_1
  CL3_Model_Inductives_BlockRecAssembly_2 CL3_Model_Inductives_BlockRecAssembly_3
  CL3_Model_Inductives_BlockRecAssembly_4 CL3_Model_Inductives_BlockRecAssembly_5
  CL3_Model_Inductives_BlockRecAssembly_6 CL3_Model_Inductives_BlockRecAssembly_7 CL3_Model_Levels_1
  CL3_Model_Levels_2 CL3_Kernel_TypeChecker_1 CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2
  CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Swap_1
  CL3_Model_Swap_2 CL3_Model_Swap_3 CL3_Model_Inductives_BlockStageRec_1 CL3_Model_Inductives_BlockStageRec_2
  CL3_Model_Inductives_BlockStageRec_3 CL3_Model_Inductives_BlockStageRec_4
  CL3_Model_Inductives_BlockStageRec_5 CL3_Model_Inductives_BlockStageRec_6 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Denote_EnvExtend_1 CL3_Verify_Denote_EnvExtend_2
  CL3_Verify_Denote_EnvExtend_3 CL3_Verify_Denote_EnvExtend_4 CL3_Verify_Denote_EnvExtend_5
  CL3_Verify_Denote_AcvalCongr_1 CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2
  CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRuleRhs_read_run  Model_Inductives_BlockRecData.lean:1474 *)
Theorem CL_Model_blockRuleRhs_read_run:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (s:(CL_Name -> num) -> num) (eqs:(CL_Name -> num) -> CL_Term_Term list).
          CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
          (!(rc:CL_RecShape). MEM rc p.recs ==> ~MEM rc.cvR.name CL_reservedBasisNames) ==>
          ALL_DISTINCT
            (MAP (\(x:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). (FST x).name)
               rs) ==>
          CL_Model_BlockRecLeafOk L envC (FST mpC) rs s eqs ==>
          (!(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L (CL_consBlockRecsR R p 0 rs envC) m3 ==>
             m3 = CL_Model_blockRecAcv (FST mpC) envC rs s eqs ==>
             (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                MEM r rs ==>
                (!(rhsA:CL_Expr).
                   MEM rhsA (FST (SND r)) ==>
                   (!(phi:CL_Name -> num) (us:CL_Level list).
                      CL_Verify_denote m3 (CL_consBlockRecsR R p 0 rs envC) phi 0
                        (CL_Expr_instantiateLevelParams (FST r).levelParams us rhsA) =
                        SOME
                          (CL_Model_blockRuleRaOf m3 (CL_consBlockRecsR R p 0 rs envC) rhsA
                             (CL_Level_substFn phi (FST r).levelParams us))) /\
                   (!(psi:CL_Name -> num) (rho:num -> 'V).
                      CL_Semantics_WellDenoted L rho
                        (CL_Model_blockRuleRaOf m3 (CL_consBlockRecsR R p 0 rs envC) rhsA psi)))))))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  qspec_then ‘L’ mp_tac CL_Model_blockRecBareModel_run >> simp[] >>
  disch_then (qspecl_then [‘envC’,‘mpC’] mp_tac) >> simp[] >>
  disch_then (qspecl_then [‘p’,‘rs’,‘FF’,‘s’,‘eqs’] mp_tac) >> simp[] >>
  simp[CL_Model_bareOf_def] >> strip_tac >>
  drule_all CL_recStage_facts >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule_all CL_Model_recStage_rhsInfer >> strip_tac >>
  ‘!psi e. CL_Verify_denote m3 (CL_consBlockRecsBare p 0 (MAP (\r. (FST r,FST (SND (SND r)))) rs) envC) psi 0 e =
           CL_Verify_denote m3 (CL_consBlockRecsR R p 0 rs envC) psi 0 e’ by (
    rpt gen_tac >> irule CL_Model_denote_swap >> irule CL_SwapShList_congrEnv >>
    simp[CL_consBlockRecsR_tables, CL_consBlockRecsBare_tables] >>
    qspecl_then [‘R’,‘p’,‘0’,‘rs’,‘envC’,‘envC’] mp_tac CL_Model_swapShList_consBlockRecsR >>
    simp[CL_SwapShList_of_eq, CL_Model_bareOf_def]) >>
  ‘!psi. ?Ra. CL_Verify_denote m3 (CL_consBlockRecsR R p 0 rs envC) psi 0 rhsA = SOME Ra /\
              !rho. CL_Semantics_WellDenoted L rho Ra’ by (
    gen_tac >> qspec_then ‘L’ mp_tac CL_Model_blockRuleRhs_reads >> simp[] >>
    disch_then (qspecl_then [‘CL_consBlockRecsBare p 0 (MAP (\r. (FST r,FST (SND (SND r)))) rs) envC’,‘mpR’] mp_tac) >>
    simp[] >>
    disch_then (qspecl_then [‘FF’,‘rhsA’,‘tyR’] mp_tac) >> simp[] >>
    disch_then (qspec_then ‘psi’ strip_assume_tac) >>
    qexists_tac ‘Ra’ >> gvs[]) >>
  ‘CL_Model_AcvalParamsAt (CL_consBlockRecsR R p 0 rs envC) m3’ by (
    qpat_x_assum ‘CL_Model_EnvModel L (CL_consBlockRecsR _ _ _ _ _) _’ mp_tac >>
    simp[CL_Model_EnvModel_def, CL_Model_AcvalParamsAt_def]) >>
  drule CL_Model_denote_instLevels >> strip_tac >>
  rw[CL_Model_blockRuleRaOf_def]
  >- (qpat_x_assum ‘!psi. ?Ra. _’ (qspec_then ‘CL_Level_substFn phi (FST r).levelParams us’ strip_assume_tac) >>
      simp[CLT_PreludeTheory.CL_Option_getD_def])
  >- (qpat_x_assum ‘!psi. ?Ra. _’ (qspec_then ‘psi’ strip_assume_tac) >>
      simp[CLT_PreludeTheory.CL_Option_getD_def])
QED

(* Lean: ConLeche.Model.blockRecDenote_cross  Model_Inductives_BlockRecData.lean:1577 *)
Theorem CL_Model_blockRecDenote_cross:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (s:(CL_Name -> num) -> num) (eqs:(CL_Name -> num) -> CL_Term_Term list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
       (!(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L (CL_consBlockRecsR R p 0 rs envC) m3 ==>
          m3 = CL_Model_blockRecAcv (FST mpC) envC rs s eqs ==>
          (!(psi:CL_Name -> num) (d:num) (e:CL_Expr).
             CL_Verify_ConstsBound envC e ==>
             (!(ea:CL_Term_Term).
                CL_Verify_denote (FST mpC) envC psi d e = SOME ea ==>
                CL_Verify_denote m3 (CL_consBlockRecsR R p 0 rs envC) psi d e = SOME ea))))
Proof
  rpt strip_tac >> rw[] >>
  drule CL_recStage_cvFacts >> strip_tac >>
  irule CL_Model_denote_consBlockRecsR_mono >> simp[] >>
  qexists_tac ‘FST mpC’ >> rw[CL_Model_blockRecAcv_def] >>
  irule CL_Model_blockRecAcvOf_of_ne >> rw[MEM_MAP] >> metis_tac[]
QED

(* Lean: ConLeche.Model.blockRecAcv_stored  Model_Inductives_BlockRecData.lean:1597 *)
Theorem CL_Model_blockRecAcv_stored:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (s:(CL_Name -> num) -> num) (eqs:(CL_Name -> num) -> CL_Term_Term list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
       (!(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L (CL_consBlockRecsR R p 0 rs envC) m3 ==>
          m3 = CL_Model_blockRecAcv (FST mpC) envC rs s eqs ==>
          (!(n:CL_Name). IS_SOME (CL_Env_findQ envC n) ==> m3 n = FST mpC n)))
Proof
  rpt strip_tac >> rw[CL_Model_blockRecAcv_def] >>
  irule CL_Model_blockRecAcvOf_of_ne >> rw[MEM_MAP] >>
  CCONTR_TAC >> gvs[] >>
  drule_all CL_recStage_cvFacts >> strip_tac >> gvs[]
QED

(* Lean: ConLeche.Model.blockRecDenote_cross_eq  Model_Inductives_BlockRecData.lean:1614 *)
Theorem CL_Model_blockRecDenote_cross_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (s:(CL_Name -> num) -> num) (eqs:(CL_Name -> num) -> CL_Term_Term list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
       (!(psi:CL_Name -> num) (d:num) (e:CL_Expr).
          CL_Verify_ConstsBound envC e ==>
          CL_Verify_denote (FST mpC) envC psi d e =
            CL_Verify_denote (CL_Model_blockRecAcv (FST mpC) envC rs s eqs)
              (CL_consBlockRecsR R p 0 rs envC)
              psi
              d
              e))
Proof
  rpt strip_tac >>
  drule CL_recStage_cvFacts >> strip_tac >>
  drule CL_recStage_reserved >> strip_tac >>
  ‘!sn i. CL_Env_findProjQ (CL_consBlockRecsR R p 0 rs envC) sn i = CL_Env_findProjQ envC sn i’ by (
    irule CL_Model_findProjQ_consBlockRecsR >> fs[CL_Model_EnvModel_def]) >>
  ‘CL_Verify_FindPreserved envC (CL_consBlockRecsR R p 0 rs envC)’ by (
    rw[CL_Verify_FindPreserved_def] >>
    qspecl_then [‘R’,‘p’,‘rs’,‘envC’] mp_tac CL_Model_findQ_consBlockRecsR_keep >> simp[] >> metis_tac[]) >>
  ‘CL_Verify_LitGuardsAgree envC (CL_consBlockRecsR R p 0 rs envC)’ by (
    rw[CL_Verify_LitGuardsAgree_def]
    >- (qspecl_then [‘R’,‘p’,‘rs’,‘envC’] mp_tac CL_natLitSupported_consBlockRecsR >> simp[])
    >- (qspecl_then [‘R’,‘p’,‘rs’,‘envC’] mp_tac CL_strLitSupported_consBlockRecsR >> simp[])) >>
  qspecl_then [‘envC’,‘CL_consBlockRecsR R p 0 rs envC’,‘CL_Model_blockRecAcv (FST mpC) envC rs s eqs’,‘psi’]
    mp_tac CL_Verify_denote_envExtend >>
  simp[CL_Verify_DenotePEnvExtend_def] >>
  disch_then (qspecl_then [‘d’,‘e’] mp_tac) >> simp[] >>
  disch_then (fn th => rewrite_tac [GSYM th]) >>
  irule CL_Verify_denote_acval_congr >> rw[CL_Model_blockRecAcv_def] >>
  irule EQ_SYM >>
  irule CL_Model_blockRecAcvOf_of_ne >> rw[MEM_MAP] >>
  CCONTR_TAC >> gvs[] >>
  first_x_assum drule >> strip_tac >> gvs[]
QED

(* Lean: ConLeche.Model.blockRuleTVa_run  Model_Inductives_BlockRecData.lean:1654 *)
Theorem CL_Model_blockRuleTVa_run:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (s:(CL_Name -> num) -> num) (eqs:(CL_Name -> num) -> CL_Term_Term list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
       (!(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L (CL_consBlockRecsR R p 0 rs envC) m3 ==>
          m3 = CL_Model_blockRecAcv (FST mpC) envC rs s eqs ==>
          (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL j rs = SOME r ==>
             (!(phi:CL_Name -> num) (us:CL_Level list) (TVa:CL_Term_Term).
                CL_Verify_denote m3 (CL_consBlockRecsR R p 0 rs envC) phi 0
                  (CL_Expr_instantiateLevelParams (FST r).levelParams us (FST r).type) =
                  SOME TVa ==>
                TVa =
                  CL_Model_blockRecTyAV (FST mpC) envC rs (CL_Level_substFn phi (FST r).levelParams us) j))))
Proof
  rpt strip_tac >>
  ‘MEM r rs’ by (gvs[oEL_THM, MEM_EL] >> metis_tac[]) >>
  ‘CL_Model_AcvalParamsAt (CL_consBlockRecsR R p 0 rs envC) m3’ by (
    qpat_x_assum ‘CL_Model_EnvModel L (CL_consBlockRecsR _ _ _ _ _) _’ mp_tac >>
    simp[CL_Model_EnvModel_def, CL_Model_AcvalParamsAt_def]) >>
  drule CL_Model_denote_instLevels >> strip_tac >>
  qspec_then ‘L’ mp_tac CL_Model_recStage_tyPis >> simp[] >>
  disch_then (qspecl_then [‘envC’,‘mpC’] mp_tac) >> simp[] >>
  disch_then (qspecl_then [‘p’,‘rs’,‘FF’] mp_tac) >> simp[] >>
  disch_then (qspecl_then [‘j’,‘r’] mp_tac) >> simp[] >>
  disch_then (qspec_then ‘CL_Level_substFn phi (FST r).levelParams us’ strip_assume_tac) >>
  drule_all CL_recStage_facts >> strip_tac >>
  drule CL_Verify_constsBound_of_constsResolve >> strip_tac >> gvs[] >>
  qspec_then ‘L’ mp_tac CL_Model_blockRecDenote_cross >> simp[] >>
  disch_then (qspecl_then [‘R’,‘envC’,‘p’,‘rs’,‘FF’,‘s’,‘eqs’,‘mpC’] mp_tac) >> simp[] >>
  disch_then (qspecl_then [‘CL_Level_substFn phi (FST r).levelParams us’,‘0’,‘(FST r).type’] mp_tac) >>
  simp[]
QED
