Theory CL3_Model_Inductives_TargetNodeList_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote
  CLT_Model_Env_EnvModel CLT_Semantics_Sat CLT_SetTheory_Derive_LfpTuple CLT_Verify_Denote_Lemmas
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Verify_Level
  CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_TargetNodeRb_1
  CL3_Model_Inductives_TargetNodeTie_1 CL3_Model_Inductives_TargetNodeTie_2
  CL3_Model_Inductives_TargetRuleData_1 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Verify_Inductives_PosNodes_1 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4
  CL3_Model_Cover_5 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_TargetClass_1 CL3_Model_Inductives_TargetClass_2
  CL3_Model_Inductives_TargetOutRows_1 CL3_Model_Inductives_TargetOutRows_2 CL3_Model_Inductives_ContN2_1
  CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4
  CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7
  CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10
  CL3_Model_Inductives_TargetNodeList_1 CL3_Model_Inductives_TargetNodeList_2
  CL3_Model_Inductives_TargetNodeList_3 CL3_Model_Inductives_TargetNodeList_4
  CL3_Model_Inductives_TargetNodeList_5 CL3_Model_Inductives_TargetNodeList_6
  CL3_Model_Inductives_TargetNodeList_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.nlRel_tie  Model_Inductives_TargetNodeList.lean:279 *)
Theorem CL_Model_nlRel_tie:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(ctx:CL_NestCtx) (d:'V CL_Model_BlockData) (p:CL_BlockShape) (formerTys:CL_Expr list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (ns:CL_PosTree list) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list) (FF:num).
          CL_Model_LfpCover L envC (SND mpC) [] ==>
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
          CL_Model_NodeFrameTie L (FST mpC) ctx p out ns psi rho xs envC FF formerTys ==>
          (!(c:num) (b:num).
             c < LENGTH (CL_tgtRs out) ==>
             CL_Model_nlRel L (FST mpC) ctx d p out ns psi rho xs envC FF formerTys c b ==>
             CL_Model_tgtClsD d Dc out c = CL_Model_nlDb L envC mpC d ns b /\
             CL_Model_tgtClspsi cvc out psi c = CL_Model_nlpsi envC ns psi b /\
             CL_Model_tgtClsFr L d (FST mpC) envC p out psi rho xs c =
               CL_Model_nlFr L envC mpC ctx d ns psi rho xs b)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_nlRel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_nlRel_def])
  >- fs [CL_Model_tgtClsD_def, CL_Model_tgtClspsi_def, CL_Model_tgtClsFr_def,
         CL_Model_nlDb_def, CL_Model_nlpsi_def, CL_Model_nlFr_def] >>
  `b <> 0` by (Cases_on `b` >> fs []) >>
  qabbrev_tac `tt = CL_List_getD ns (b - 1) CL_instInhabitedPosTree` >>
  `MEM tt ns` by (unabbrev_all_tac >> metis_tac [CL_Model_getD_mem_of_lt]) >>
  qpat_assum `CL_Model_NodeMajor _ _ _ _ _ _ _`
    (fn th => strip_assume_tac (REWRITE_RULE [CL_Model_NodeMajor_def] th)) >>
  `CL_Semantics_SpineFit L rho
      (CL_Model_blockRulePdomsAV (FST mpC) envC p (CL_tgtRs out) psi c) xs`
    by fs [CL_Model_tgtClsG_def] >>
  `LENGTH xs = CL_Model_tgtRP p c` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  qpat_x_assum `CL_Model_NodeListFacts _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_NodeListFacts_def]) >>
  qpat_x_assum `CL_Model_NodeFrameTie _ _ _ _ _ _ _ _ _ _ _ _`
    (assume_tac o REWRITE_RULE [CL_Model_NodeFrameTie_def]) >>
  `?dsa. CL_Verify_DenoteSpine (FST mpC) envC psi
     (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_occ tt))) (CL_PosTree_key tt).ds dsa`
    by metis_tac [] >>
  fs [CL_Model_nlDb_def, CL_Model_nlpsi_def, CL_Model_nlFr_def] >>
  unabbrev_all_tac >>
  irule (Q.SPECL [`CL_Model_BlockData_toLfp d`, `d`, `Dc`, `mc`, `cvc`,
              `p`, `out`, `psi`, `rho`, `xs`, `ctx`, `CL_List_getD ns (b - 1) CL_instInhabitedPosTree`,
              `c`, `FF`, `formerTys`]
    (UNDISCH (Q.SPEC `[]` (UNDISCH (Q.SPECL [`envC`, `mpC`]
         (UNDISCH (Q.SPEC `L` CL_Model_tgtNodeTie))))))) >>
  (TRY (qexists_tac `dsa`)) >> metis_tac []
QED

(* Lean: ConLeche.Model.nlRel_live  Model_Inductives_TargetNodeList.lean:313 *)
Theorem CL_Model_nlRel_live:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(ctx:CL_NestCtx) (d:'V CL_Model_BlockData) (p:CL_BlockShape) (formerTys:CL_Expr list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (ns:CL_PosTree list) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list) (FF:num).
          CL_Model_LfpCover L envC (SND mpC) [] ==>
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
          CL_Model_NodeFrameTie L (FST mpC) ctx p out ns psi rho xs envC FF formerTys ==>
          (!(c:num) (b:num).
             c < LENGTH (CL_tgtRs out) ==>
             CL_Model_nlRel L (FST mpC) ctx d p out ns psi rho xs envC FF formerTys c b ==>
             CL_Model_tgtClsLive L d Dc cvc (FST mpC) envC p out psi rho xs c ==>
             CL_Model_nlLive L envC mpC ctx d ns psi rho xs b)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  Cases_on `b = 0` >> simp [CL_Model_nlLive_def] >>
  ` (CL_Model_tgtMajor out c).member = NONE` by
     (qpat_x_assum `CL_Model_nlRel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
      simp [CL_Model_nlRel_def, CL_Model_NodeMajor_def]) >>
  mp_tac (Q.SPECL [`ctx`, `d`, `p`, `formerTys`, `out`, `Dc`, `mc`, `cvc`,
                      `ns`, `psi`, `rho`, `xs`, `FF`]
    (UNDISCH (Q.SPECL [`envC`, `mpC`] (UNDISCH (Q.SPEC `L` CL_Model_nlRel_tie))))) >>
  simp [] >> disch_then (qspecl_then [`c`, `b`] mp_tac) >> simp [] >> strip_tac >>
  fs [CL_Model_tgtClsLive_def]
QED
