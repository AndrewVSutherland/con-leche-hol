Theory CL3_Model_Inductives_TargetNodeList_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT_SetModel_TupleTower CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_Inductives_BlockShape
  CL3_Model_Inductives_TargetNodeRb_1 CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_TargetRuleData_1 CL3_Verify_Inductives_PosNodes_1
  CL3_Model_Inductives_TargetNodePres_1 CL3_Model_Inductives_TargetClass_1 CL3_Model_Inductives_TargetClass_2
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_12
  CL3_Model_Inductives_BlockRecData_13 CL3_Model_Inductives_BlockRecData_14
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRecData_16
  CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_BlockRecData_18 CL3_SetModel_UnionRec_1
  CL3_Kernel_Inductives_BlockShape_1 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_4 CL3_Model_Inductives_BlockRecPreRun_5
  CL3_Model_Inductives_BlockRecPreRun_6 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_8 CL3_Model_Inductives_BlockRecPreRun_9
  CL3_Model_Inductives_BlockRecPreRun_10 CL3_Model_Inductives_BlockRecPreRun_11
  CL3_Model_Inductives_BlockRecPreRun_12 CL3_Model_Inductives_BlockRecPreRun_13
  CL3_Model_Inductives_BlockRecPreRun_14 CL3_Model_Inductives_BlockRecPreRun_15
  CL3_Model_Inductives_BlockRecPreRun_16 CL3_Model_Inductives_BlockRecPreRun_17 CL3_Model_Cover_1
  CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Inductives_TargetNodeList_1 CL3_Model_Inductives_TargetNodeList_2
  CL3_Model_Inductives_TargetNodeList_3 CL3_Model_Inductives_TargetNodeList_4
  CL3_Model_Inductives_TargetNodeList_5 CL3_Model_Inductives_TargetNodeList_6
  CL3_Model_Inductives_TargetNodeList_7 CL3_Model_Inductives_TargetNodeList_8
  CL3_Model_Inductives_TargetNodeList_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.tgtNodePres_of_list  Model_Inductives_TargetNodeList.lean:341 *)
Theorem CL_Model_tgtNodePres_of_list:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(ctx:CL_NestCtx) (d:'V CL_Model_BlockData) (p:CL_BlockShape) (formerTys:CL_Expr list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (ns:CL_PosTree list) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list) (FF:num).
          CL_Model_LfpCover L envC (SND mpC) [] ==>
          MEM (CL_Model_BlockData_toLfp d) (SND mpC) ==>
          CL_Model_NodeListFacts L envC mpC ctx ns ==>
          (!(c:num).
             c < LENGTH (CL_tgtRs out) ==>
             (CL_Model_tgtMajor out c).member = NONE ==>
             CL_Model_TgtOutCls L envC (SND mpC) (CL_Model_tgtMajor out c) (Dc c) (mc c) (cvc c)) ==>
          (!(c:num).
             c < LENGTH (CL_tgtRs out) ==>
             (CL_Model_tgtMajor out c).member = NONE ==>
             Dc c = CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) (CL_Model_tgtMajor out c).ind) ==>
          (!(c:num). c < LENGTH (CL_tgtRs out) ==> ctx.nP <= CL_Model_tgtRP p c) ==>
          (!(c:num).
             c < LENGTH (CL_tgtRs out) ==>
             LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC p (CL_tgtRs out) psi c) = CL_Model_tgtRP p c) ==>
          (!(c:num).
             c < LENGTH (CL_tgtRs out) ==>
             IS_SOME (CL_Model_tgtMajor out c).member ==>
             CL_BlockShape_recTgtAt p c < (CL_Model_BlockData_toLfp d).N) ==>
          (!(c:num).
             c < LENGTH (CL_tgtRs out) ==>
             CL_Model_blockRecNCt (CL_tgtRs out) c = (CL_Model_tgtClsD d Dc out c).nctors (CL_Model_tgtClsM mc p out c)) ==>
          (!(call:'V list -> num -> num -> 'V list -> 'V -> bool)
            (Dy:num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool).
             CL_Model_TgtNodeDyn L FF envC mpC ctx d p formerTys out Dc mc cvc ns psi rho xs call Dy ==>
             CL_Model_NodeFrameTie L (FST mpC) ctx p out ns psi rho xs envC FF formerTys ==>
             CL_Model_NodeListCover L (FST mpC) envC ctx d p out ns psi rho xs FF formerTys ==>
             (?(P:num # (num -> 'V CL_Model_LfpDatum) # (num -> CL_Name -> num) # (num -> num -> 'V) # (num -> bool) # (num -> num) # num # (num -> (num -> num -> 'V -> 'V -> bool) -> (num -> 'V) -> bool) # (num -> num -> bool) # (num -> num -> num)).
                CL_Model_TgtNodePres L envC (FST mpC) p out d Dc mc cvc psi rho xs call P /\
                CL_Model_TgtNodeHex L envC (FST mpC) p out d Dc mc cvc psi rho xs call P))))
Proof
  rpt strip_tac
  >> ‘!b. MEM (CL_Model_nlDb L envC mpC d ns b) (SND mpC)’ by
       (gen_tac >> simp [CL_Model_nlDb_def] >> IF_CASES_TAC >> simp []
        >> mp_tac (Q.SPEC ‘CL_Model_BlockData_toLfp d’
             (UNDISCH (Q.SPECL [‘envC’, ‘mpC’]
               (UNDISCH (Q.SPEC ‘L’ CL_Model_lfpSel_mem_blocks))))) >> simp [])
  >> ‘!D. MEM D (SND mpC) ==> CL_Model_LfpClause L (FST mpC) D’ by
       (mp_tac (Q.SPECL [‘envC’, ‘mpC’]
          (UNDISCH (Q.SPEC ‘L’ CL_Model_EnvModelM_lfpClause_of_mem))) >> simp [])
  >> qabbrev_tac ‘R = CL_Model_nlRel L (FST mpC) ctx d p out ns psi rho xs envC FF formerTys’
  >> qabbrev_tac ‘liveC = CL_Model_tgtClsLive L d Dc cvc (FST mpC) envC p out psi rho xs’
  >> ‘!c b. c < LENGTH (CL_tgtRs out) ==> R c b ==>
        CL_Model_tgtClsD d Dc out c = CL_Model_nlDb L envC mpC d ns b /\
        CL_Model_tgtClspsi cvc out psi c = CL_Model_nlpsi envC ns psi b /\
        CL_Model_tgtClsFr L d (FST mpC) envC p out psi rho xs c =
          CL_Model_nlFr L envC mpC ctx d ns psi rho xs b’ by
       (qunabbrev_tac ‘R’ >>
        mp_tac (Q.SPECL [‘ctx’,‘d’,‘p’,‘formerTys’,‘out’,‘Dc’,‘mc’,‘cvc’,‘ns’,‘psi’,‘rho’,‘xs’,‘FF’]
          (UNDISCH (Q.SPECL [‘envC’, ‘mpC’]
            (UNDISCH (Q.SPEC ‘L’ CL_Model_nlRel_tie))))) >> simp [])
  >> ‘!c b. c < LENGTH (CL_tgtRs out) ==> R c b ==> liveC c ==>
        CL_Model_nlLive L envC mpC ctx d ns psi rho xs b’ by
       (qunabbrev_tac ‘R’ >> qunabbrev_tac ‘liveC’ >>
        mp_tac (Q.SPECL [‘ctx’,‘d’,‘p’,‘formerTys’,‘out’,‘Dc’,‘mc’,‘cvc’,‘ns’,‘psi’,‘rho’,‘xs’,‘FF’]
          (UNDISCH (Q.SPECL [‘envC’, ‘mpC’]
            (UNDISCH (Q.SPEC ‘L’ CL_Model_nlRel_live))))) >> simp [])
  >> ‘!c. (CL_Model_tgtMajor out c).member = NONE ==> c < LENGTH (CL_tgtRs out) ==>
          mc c < (Dc c).N’ by
       (rpt strip_tac
        >> ‘CL_Model_TgtOutCls L envC (SND mpC) (CL_Model_tgtMajor out c) (Dc c) (mc c) (cvc c)’ by
             metis_tac []
        >> fs [CL_Model_TgtOutCls_def]
        >> ‘CL_Model_LfpClause L (FST mpC) (Dc c)’ by metis_tac []
        >> pop_assum (strip_assume_tac o REWRITE_RULE [CL_Model_LfpClause_def])
        >> metis_tac [LESS_LESS_EQ_TRANS])
  >> qexists_tac ‘(LENGTH ns + 1, CL_Model_nlDb L envC mpC d ns, CL_Model_nlpsi envC ns psi,
           CL_Model_nlFr L envC mpC ctx d ns psi rho xs, CL_Model_nlLive L envC mpC ctx d ns psi rho xs,
           CL_Model_nlDp ns, CL_Model_nlDd ns, Dy, (\c b. R c b /\ liveC c),
           (\c b. CL_Model_tgtClsM mc p out c))’
  >> qpat_x_assum ‘CL_Model_TgtNodeDyn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _’
       (strip_assume_tac o REWRITE_RULE [CL_Model_TgtNodeDyn_def])
  >> PURE_REWRITE_TAC [CL_Model_TgtNodePres_def, CL_Model_TgtNodeHex_def, FST, SND]
  >> BETA_TAC
  >> rpt conj_tac
  >- (simp [CL_Model_nlDp_lt])
  >- (gen_tac >> strip_tac
      >> qpat_x_assum ‘!D. MEM D _ ==> CL_Model_LfpClause _ _ D’ irule >> simp [])
  >- (first_assum ACCEPT_TAC)
  >- (first_assum ACCEPT_TAC)
  >- (first_assum ACCEPT_TAC)
  >- (rpt strip_tac >> qpat_x_assum ‘R c b’ mp_tac
      >> simp [Abbr ‘R’, CL_Model_nlRel_def] >> rpt strip_tac >> decide_tac)
  >- (rpt strip_tac
      >> ‘CL_Model_tgtClsD d Dc out c = CL_Model_nlDb L envC mpC d ns b’ by metis_tac []
      >> pop_assum (fn th => REWRITE_TAC [GSYM th])
      >> Cases_on ‘(CL_Model_tgtMajor out c).member’
      >> fs [CL_Model_tgtClsD_def, CL_Model_tgtClsM_def]
      >> metis_tac [optionTheory.IS_SOME_DEF])
  >- (metis_tac [])
  >- (metis_tac [])
  >- (metis_tac [])
  >- simp []
  >- (simp [Abbr ‘R’, CL_Model_nlRel_def] >> metis_tac [])
  >- (metis_tac [])
  >- (rpt strip_tac
      >> ‘CL_Model_tgtClsD d Dc out c = CL_Model_nlDb L envC mpC d ns b’ by metis_tac []
      >> qpat_x_assum ‘!c. c < LENGTH (CL_tgtRs out) ==> CL_Model_blockRecNCt _ c = _’
           (qspec_then ‘c’ mp_tac)
      >> simp [] >> disch_then SUBST1_TAC >> fs [CL_Model_LfpDatum_HFits_def])
  >- (rpt strip_tac >> fs [Abbr ‘R’, Abbr ‘liveC’]
      >> qpat_x_assum ‘!c b. _ ==> CL_Model_nlRel _ _ _ _ _ _ _ _ _ _ _ _ _ c b ==> _’
           (qspecl_then [‘c’, ‘b’] mp_tac)
      >> simp []
      >> disch_then (qspecl_then [‘t’, ‘j’, ‘fs’] mp_tac)
      >> simp []
      >> disch_then (qspecl_then [‘c'’, ‘t'’, ‘y’] mp_tac)
      >> simp [] >> strip_tac
      >> qexists_tac ‘b'’ >> simp [] >> metis_tac [CL_Model_tgtClsIs_guard])
  >- (rpt strip_tac >> simp [Abbr ‘R’, Abbr ‘liveC’, CL_Model_nlRel_def]
      >> Cases_on ‘(CL_Model_tgtMajor out c).member’
      >- (fs [CL_Model_NodeListCover_def]
          >> qpat_x_assum ‘!c. _ ==> _ ==> _ ==> ?t. _’ (qspec_then ‘c’ mp_tac)
          >> simp [] >> disch_then (qx_choose_then ‘u’ strip_assume_tac)
          >> qpat_x_assum ‘MEM u ns’
               (qx_choose_then ‘i’ strip_assume_tac o REWRITE_RULE [MEM_EL])
          >> ‘SUC i <= LENGTH ns’ by decide_tac
          >> ‘CL_List_getD ns (SUC i - 1) CL_instInhabitedPosTree = u’ by
               simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def]
          >> qexists_tac ‘SUC i’ >> fs [])
      >> qexists_tac ‘0’ >> simp [])
QED
