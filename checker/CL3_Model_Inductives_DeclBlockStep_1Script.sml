Theory CL3_Model_Inductives_DeclBlockStep_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_PropWhen CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Kernel_Expr CLT_SetTheory_Derive_Pt
  CLT_Kernel_CoreDefs CLT_Verify_Denote_VClosed CL_Verify_PropWhen_1 CLT_Kernel_Name CLT3_Kernel_CoreDefs
  CLT_Verify_Inductives_NestedRead CLT_Semantics_Interp CLT3_Kernel_Inductives_StructParts
  CLT3_Kernel_Inductives_BlockTail CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead
  CLT_Semantics_WellDenoted CLT3_Kernel_Inductives_RecCheck CLT_SetTheory_Derive_LfpTuple CLT_Kernel_ExprOps
  CLT_Semantics_Tower_TowerKit CLT3_Kernel_Inductives_BlockInstall CLT_Kernel_Level CLT_Semantics_Sat
  CLT_SetTheory_Core CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CLT3_Kernel_Inductives_StreamRecs
  CLT_SetModel_TupleTower CLT_Verify_EnvWF CL_Kernel_Name_1 CLT_Model_Currency CLT_Verify_Denote
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_PosDerivTie_1
  CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2 CL3_Model_Inductives_BlockAbsRead_1
  CL3_Kernel_Inductives_BlockTail_1 CL3_Model_Inductives_BlockCover_1 CL3_Model_Inductives_BlockCover_2
  CL3_Model_Inductives_BlockCover_3 CL3_Model_Inductives_BlockCover_4 CL3_Model_Inductives_BlockCover_5
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_Verify_Inductives_BlockInv_1 CL3_Verify_Inductives_BlockInv_2 CL3_Verify_Inductives_BlockInv_3
  CL3_Verify_Inductives_BlockInv_4 CL3_Model_Inductives_BlockAssembly_1 CL3_Model_Inductives_BlockAssembly_2
  CL3_Model_Inductives_BlockAssembly_3 CL3_Model_Inductives_BlockAssembly_4
  CL3_Model_Inductives_BlockAssembly_5 CL3_Model_Inductives_BlockAssembly_6
  CL3_Model_Inductives_BlockAssembly_7 CL3_Model_Inductives_BlockAssembly_8
  CL3_Model_Inductives_BlockAssembly_9 CL3_Verify_Inductives_StreamRecsInv_1
  CL3_Verify_Inductives_StreamRecsInv_2 CL3_Model_Inductives_BlockCtorReads_1 CL3_Verify_Denote_EnvExtend_1
  CL3_Verify_Denote_EnvExtend_2 CL3_Verify_Denote_EnvExtend_3 CL3_Verify_Denote_EnvExtend_4
  CL3_Verify_Denote_EnvExtend_5 CL3_Model_Inductives_RunEnv_1 CL3_Model_Inductives_RunEnv_2
  CL3_Model_Inductives_RunEnv_3 CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2
  CL3_Verify_Cached_GenRecC_3 CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5
  CL3_Verify_Cached_GenRecC_6 CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8
  CL3_Verify_Cached_GenRecC_9 CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11
  CL3_Verify_Cached_GenRecC_12 CL3_Verify_Cached_GenRecC_13 CL3_Verify_Cached_GenRecC_14
  CL3_Verify_Cached_GenRecC_15 CL3_Verify_Cached_GenRecC_16 CL3_Verify_Cached_GenRecC_17
  CL3_Verify_Cached_GenRecC_18 CL3_Verify_Cached_GenRecC_19 CL3_Verify_Cached_GenRecC_20
  CL3_Verify_Cached_GenRecC_21 CL3_Verify_Cached_GenRecC_22 CL3_Verify_Cached_GenRecC_23
  CL3_Verify_Cached_GenRecC_24 CL3_Verify_Cached_GenRecC_25 CL3_Verify_Cached_GenRecC_26
  CL3_Verify_Cached_GenRecC_27 CL3_Verify_Cached_GenRecC_28 CL3_Verify_Cached_GenRecC_29
  CL3_Verify_Cached_GenRecC_30 CL3_Verify_Cached_GenRecC_31 CL3_Verify_Cached_GenRecC_32
  CL3_Verify_Cached_GenRecC_33 CL3_Verify_Cached_GenRecC_34 CL3_Verify_Cached_GenRecC_35
  CL3_Verify_Cached_GenRecC_36 CL3_Verify_Cached_GenRecC_37 CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_Semantics_Inductives_DeclBlockWF_1 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Verify_Inductives_BlockWF_1
  CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4
  CL3_Model_Inductives_BlockStageTables_1 CL3_Model_Inductives_BlockStageTables_2
  CL3_Model_Inductives_BlockStageTables_3 CL3_Model_Inductives_BlockDatum_1 CL3_Model_Inductives_BlockDatum_2
  CL3_Model_Inductives_BlockDatum_3 CL3_Model_Inductives_BlockDatum_4 CL3_Model_Inductives_BlockDatum_5
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_Inductives_NfMemberFree_1
  CL3_Verify_Inductives_NfMemberFree_2 CL3_Verify_Inductives_NfMemberFree_3
  CL3_Verify_Inductives_NfMemberFree_4 CL3_Verify_Inductives_NfMemberFree_5
  CL3_Verify_Inductives_NfMemberFree_6 CL3_Verify_Inductives_NfMemberFree_7
  CL3_Verify_Inductives_NfMemberFree_8 CL3_Model_Inductives_BlockCaps_1 CL3_Model_Inductives_DeclBlock_1
  CL3_Model_Inductives_DeclBlock_2 CL3_Model_Inductives_DeclBlock_3 CL3_Model_Inductives_DeclBlock_4
  CL3_Model_Inductives_DeclBlock_5 CL3_Semantics_Inductives_DeclBlock_1 CL3_Semantics_Inductives_DeclBlock_2
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Kernel_Inductives_StreamRecs_1 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Kernel_Inductives_GenRec_1 CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3 CL3_Model_Inductives_BlockStageCtors_4 CL3_Verify_EnvExt_Reads_1
  CL3_Verify_EnvExt_Reads_2 CL3_Verify_EnvExt_Reads_3 CL3_Verify_EnvExt_Reads_4 CL3_Verify_EnvExt_Reads_5
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Inductives_BlockStageRec_1 CL3_Model_Inductives_BlockStageRec_2
  CL3_Model_Inductives_BlockStageRec_3 CL3_Model_Inductives_BlockStageRec_4
  CL3_Model_Inductives_BlockStageRec_5 CL3_Model_Inductives_BlockStageRec_6 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Inductives_BlockConsFind_1
  CL3_Model_Inductives_BlockModelRecords_1 CL3_Model_Inductives_BlockModelRecords_2
  CL3_Model_Inductives_BlockModelRecords_3 CL3_Kernel_TypeChecker_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_StreamRecsSwap_1 CL3_Model_Inductives_StreamRecsSwap_2
  CL3_Model_Inductives_StreamRecsSwap_3 CL3_Model_Inductives_StreamRecsSwap_4
  CL3_Model_Inductives_BlockPosRun_1 CL3_Model_Inductives_BlockPosRun_2 CL3_Model_Inductives_BlockPosRun_3
  CL3_Model_Inductives_BlockPosRun_4 CL3_Model_Inductives_BlockPosRun_5 CL3_Model_Inductives_BlockPosRun_6
  CL3_Model_Inductives_BlockPosRun_7 CL3_Kernel_Inductives_StructInstall_1 CL3_Verify_EnvBound_1
  CL3_Verify_Denote_AcvalCongr_1 CL3_Model_Inductives_TargetClass_1 CL3_Model_Inductives_TargetClass_2
  CL3_Model_Inductives_SumKit_1 CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3
  CL3_Model_Inductives_SumKit_4 CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6
  CL3_Model_Inductives_SumKit_7 CL3_Model_Inductives_SumKit_8 CL3_Model_Inductives_SumKit_9
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Kernel_Install_1
  CL3_Model_Inductives_BlockHoleGrade_1 CL3_Model_Inductives_BlockHoleGrade_2
  CL3_Model_Inductives_BlockHoleGrade_3 CL3_Model_Inductives_BlockHoleGrade_4
  CL3_Model_Inductives_BlockHoleGrade_5 CL3_Model_Inductives_BlockHoleGrade_6
  CL3_Model_Inductives_BlockHoleGrade_7 CL3_Model_Inductives_BlockHoleGrade_8
  CL3_Model_Inductives_BlockHoleGrade_9 CL3_Kernel_CheckerBase_1 CL3_Model_Env_LfpHoleOp_1
  CL3_Model_Env_LfpHoleOp_2 CL3_Model_Env_LfpHoleOp_3 CL3_Model_Env_LfpHoleOp_4 CL3_SetModel_TaggedSum_1
  CL3_Model_Inductives_GenRecFinal_1 CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2
  CL3_Verify_Inductives_PositivityInv_1 CL3_Verify_Inductives_PositivityInv_2
  CL3_Verify_Inductives_PositivityInv_3 CL_Verify_EnvWF_1 CL3_Model_Inductives_GenRecAssembly_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun KEEP qs tac = MAP_EVERY (fn q => qpat_x_assum q mp_tac) (rev qs) >> rpt (pop_assum kall_tac) >> rpt strip_tac >> tac;
fun KEEPN qs tac = MAP_EVERY (fn q => qpat_x_assum q mp_tac) (rev qs) >> rpt (pop_assum kall_tac) >> tac;
fun EXPAND v = qpat_assum [QUOTE ("Abbrev (" ^ v ^ " = _)")] (fn th => REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]);
fun ABBR v = qpat_assum [QUOTE ("Abbrev (" ^ v ^ " = _)")] (fn th => REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]);
val ACCT = FIRST [first_assum ACCEPT_TAC, rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, first_assum (ACCEPT_TAC o GSYM)]];
fun IMP tac = impl_tac >- tac;

val bdDefs = map (fn ((_,n),(th,_,_)) => th) (List.filter (fn ((_,n),_) => String.isPrefix "CL_Model_BlockData_" n andalso String.isSuffix "_def" n andalso n <> "CL_Model_BlockData_withPhi_def" andalso n <> "CL_Model_BlockData_toLfp_def") (DB.find "CL_Model_BlockData_"));

Theorem holeOp_withPhi:
  !(L:'V CL_SetTheory_ops) d psi rhop. CL_Model_LfpDatum_holeOp L (CL_Model_BlockData_toLfp (CL_Model_BlockData_withPhi L d)) psi rhop = CL_Model_LfpDatum_holeOp L (CL_Model_BlockData_toLfp d) psi rhop
Proof
rpt gen_tac >>
  `!(D:'V CL_Model_LfpDatum) psi. CL_Model_LfpDatum_holeTm D psi = \m. CL_Semantics_holeTmAV (D.u m psi) m (D.ids m psi)` by simp [FUN_EQ_THM, CL_Model_LfpDatum_holeTm_def] >>
  `!(d:'V CL_Model_BlockData). CL_Model_BlockData_w d = \psi. CL_Level_eval psi d.resSort` by simp [FUN_EQ_THM, CL_Model_BlockData_w_def] >>
  `!(d:'V CL_Model_BlockData). CL_Model_BlockData_params d = \psi. TAKE d.nP (d.ppsM 0 psi)` by simp [FUN_EQ_THM, CL_Model_BlockData_params_def] >>
  `!(d:'V CL_Model_BlockData). CL_Model_BlockData_absF d = \psi c j. d.absFF c j psi` by simp [FUN_EQ_THM, CL_Model_BlockData_absF_def] >>
  `!(d:'V CL_Model_BlockData). CL_Model_BlockData_absE d = \psi c j. MAP (\x. CL_Term_Term_liftN d.k x (LENGTH (CL_List_getD (CL_Model_BlockData_Fss d c psi) j []))) (CL_List_getD (CL_Model_BlockData_Ess d c psi) j [])` by simp [FUN_EQ_THM, CL_Model_BlockData_absE_def] >>
  simp [CL_Model_LfpDatum_holeOp_def, CL_Model_LfpDatum_holeChains_def, CL_Model_BlockData_toLfp_def, CL_Model_BlockData_N_def] >>
  simp [CL_Model_BlockData_withPhi_def, CL_Model_BlockData_Fss_def, CL_Model_BlockData_Ess_def, CL_Model_BlockData_cds_def] >> simp bdDefs
QED

Theorem find_some_mem_local:
  !P l (x:'a). FIND P l = SOME x ==> MEM x l /\ P x
Proof
  gen_tac >> Induct >> rw [FIND_thm] >> metis_tac []
QED

(* Lean: ConLeche.Model.declBlockAt  Model_Inductives_DeclBlockStep.lean:65 *)
Theorem CL_Model_declBlockAt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env:CL_Env) (env2:CL_Env) (block:CL_ConstantInfo list) (p0:CL_BlockShape) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(ms:CL_MemberShape). MEM ms p0.members ==> ms.cvT.levelParams = CL_BlockShape_lps p0) ==>
       (!(ms:CL_MemberShape). MEM ms p0.members ==> CL_MemberAt FF env p0.nP ms) ==>
       (!(c:CL_ConstantVal # num).
          MEM c (CL_BlockShape_allCtors p0) ==>
          (FST c).levelParams = CL_BlockShape_lps p0 /\ ~MEM (FST c).name CL_reservedBasisNames) ==>
       (!(ms:CL_MemberShape). MEM ms p0.members ==> ~MEM ms.cvT.name CL_reservedBasisNames) ==>
       (!(rc:CL_RecShape). MEM rc p0.recs ==> ~MEM rc.cvR.name CL_reservedBasisNames) ==>
       CL_Semantics_DeclBlockRun FF env block p0 env2 ==>
       CL_Model_LfpCover L env (SND mp) [] ==>
       CL_Model_NatFacts env ==>
       (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          (CL_Model_EnvModel L env2 (FST mp') /\ CL_Model_EnvModelM L env2 (FST mp') (SND mp')) /\
          CL_Model_LfpCover L env2 (SND mp') [] /\
          (!(n:CL_Name). IS_SOME (CL_Env_findQ env n) ==> FST mp' n = FST mp n)))
Proof
(rpt gen_tac >> disch_tac >> rpt gen_tac >> rpt disch_tac >>
  qpat_x_assum `CL_Semantics_DeclBlockRun _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Semantics_DeclBlockRun_def]) >>
  drule CL_checkBlockInds_shape >> strip_tac >>
  `p1.members = p0.members /\ p1.recs = p0.recs` by
    asm_simp_tac (srw_ss()) [CL_BlockShape_withSort_def] >>
  `CL_BlockShape_memberNames p1 = CL_BlockShape_memberNames p0 /\
   CL_BlockShape_allCtors p1 = CL_BlockShape_allCtors p0 /\
   CL_BlockShape_lps p1 = CL_BlockShape_lps p0` by
    (qpat_x_assum `p1.members = p0.members` (fn th => simp [
       CL_BlockShape_memberNames_def, CL_BlockShape_allCtors_def, CL_BlockShape_lps_def,th])) >>
  `ALL_DISTINCT (CL_BlockShape_memberNames p1) /\
   ~MEM CL_boolTrueName (CL_BlockShape_memberNames p1) /\
   ~MEM CL_boolFalseName (CL_BlockShape_memberNames p1) /\
   ALL_DISTINCT (MAP (\x:CL_ConstantVal # num. (FST x).name) (CL_BlockShape_allCtors p1)) /\
   (!c. MEM c (CL_BlockShape_allCtors p1) ==>
          (FST c).levelParams = CL_BlockShape_lps p1 /\
          ~MEM (FST c).name CL_reservedBasisNames)` by metis_tac [] >>
  `?pps s. CL_Model_BlockFormerFacts L env (FST mp) p1
          (MAP (\x:CL_MemberShape. x.declared) p0.members) (CL_BlockShape_formers p1) pps s` by
    (drule_then (qspecl_then [`FF`, `env`, `env1`, `p0`, `isRec`, `p1`, `mp`] mp_tac)
       CL_Model_blockFormerFacts_of >> metis_tac []) >>
  drule_then (qspecl_then [`FF`, `env`, `env1`, `p0`, `isRec`, `p1`, `sortsss`, `isorts`, `mp`, `(kinds,nfs,pos)`] mp_tac)
    CL_Model_blockTablesStage_of >>
  (impl_tac >- (SIMP_TAC (srw_ss()) [] >> rpt conj_tac >> first_assum (fn th => FIRST (map ACCEPT_TAC (CONJUNCTS th))))) >> strip_tac >>
  qabbrev_tac `d = CL_Model_blockDataOf L p1 pk uOf ppsOf` >>
  qabbrev_tac `AA = CL_Model_blockLeafH d` >>
  `d.k = LENGTH p1.members /\ d.nP = p1.nP /\ d.nInst = 0 /\
   d.memberNames = CL_BlockShape_memberNames p1 /\
   (!c. d.ctorsM c = CL_List_getD (CL_BlockShape_memberCtors p1) c []) /\
   (!c. CL_Model_BlockData_memberName d c =
        CL_List_getD (CL_BlockShape_memberNames p1) c CL_Name_anonymous)` by
     (qunabbrev_tac `d` >> simp [CL_Model_blockDataOf_def, CL_Model_blockDataPre_def,
      CL_Model_BlockData_withPhi_def, CL_Model_BlockData_memberName_def, CL_BlockShape_k_def]) >>
  `0 < d.k` by (asm_simp_tac (srw_ss()) [] >> metis_tac [LENGTH,NOT_ZERO_LT_ZERO,DECIDE ``0 < SUC n``]) >>
  `LENGTH (CL_BlockShape_formers p1) = d.k /\
   LENGTH (CL_BlockShape_ctorGroups p1) = d.k /\
   LENGTH (CL_BlockShape_memberCtors p1) = d.k /\ LENGTH d.memberNames = d.k` by
    fs [CL_BlockShape_formers_def, CL_BlockShape_ctorGroups_def,
       CL_BlockShape_memberCtors_def, CL_BlockShape_memberNames_def] >>
  `!c. c < d.k ==>
       oEL c (CL_BlockShape_ctorGroups p1) = SOME (CL_Model_BlockData_memberName d c, d.ctorsM c)` by
    (rpt strip_tac >>
     `c < LENGTH p1.members` by metis_tac [] >>
     qpat_x_assum `!c. CL_Model_BlockData_memberName d c = _` (fn h1 =>
     qpat_x_assum `!c. d.ctorsM c = _` (fn h2 =>
     qpat_x_assum `c < LENGTH p1.members` (fn h3 =>
     SIMP_TAC (srw_ss()) [h1,h2,h3,CL_BlockShape_ctorGroups_def,CL_BlockShape_memberNames_def,
     CL_BlockShape_memberCtors_def,CL_List_getD_def,CL_Option_getD_def,oEL_THM,EL_MAP])))) >>
  `CL_Model_BlockCtorsStage L FF d (CL_BlockShape_lps p1) (CL_BlockShape_formers p1) p1 isRec AA env1` by
     (qpat_x_assum `CL_Model_BlockTablesStage _ _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [CL_Model_BlockTablesStage_def]) >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `envC = CL_consBlockCtors p1.nP (CL_BlockShape_ctorGroups p1) env1` >>
  `?mpC0'. (CL_Model_EnvModel L envC (FST mpC0') /\ CL_Model_EnvModelM L envC (FST mpC0') (SND mpC0')) /\
      CL_Model_BlockCtorsCore L envC (FST mpC0') d (CL_BlockShape_lps p1) (CL_BlockShape_formers p1) p1 isRec AA d.k /\
      (!n. IS_SOME (CL_Env_findQ env1 n) ==> FST mpC0' n = FST mpI n)` by
    (drule_then (qspecl_then [`FF`, `d`, `CL_BlockShape_lps p1`, `CL_BlockShape_formers p1`,
       `p1`, `isRec`, `AA`, `env1`, `CL_BlockShape_ctorGroups p1`,
       `CL_BlockShape_ctorGroups p1`, `0`, `env1`, `mpI`] mp_tac) CL_Model_stageBlockCtors >>
     SIMP_TAC (srw_ss()) [] >>
     impl_tac >-
       (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac []) >>
     qunabbrev_tac `envC` >>
     qpat_x_assum `d.nP = p1.nP` (fn th => SIMP_TAC (srw_ss()) [th])) >>
  qabbrev_tac `dcl = MAP (\x:CL_MemberShape. x.declared) p0.members` >>
  qabbrev_tac `formers = CL_BlockShape_formers p1` >>
  qabbrev_tac `names = CL_BlockShape_memberNames p1` >>
  `!m. m < d.k ==> ?cv. oEL m formers = SOME cv` by
    (rw [] >> qexists_tac `EL m formers` >> fs [oEL_EQ_EL]) >>
  `!cv. MEM cv formers ==> CL_Env_findQ env cv.name = NONE` by
    (qpat_x_assum `CL_Model_BlockFormerFacts _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Model_BlockFormerFacts_def]) >>
     metis_tac [MEM_EL,oEL_EQ_EL]) >>
  `!cv. MEM cv dcl ==> ?cvB. MEM cvB formers /\ cv.name = cvB.name` by
    (drule_then (qspecl_then [`env`,`mp`,`p1`,`dcl`,`formers`,`pps`,`s`] mp_tac) CL_Model_BlockFormerFacts_ofDcl >>
     metis_tac []) >>
  `!m cv. oEL m formers = SOME cv ==> ?cvS. oEL m dcl = SOME cvS /\ cvS.name = cv.name` by
    (drule_then (qspecl_then [`env`,`mp`,`p1`,`dcl`,`formers`,`pps`,`s`] mp_tac) CL_Model_BlockFormerFacts_dclAt >>
     metis_tac []) >>
  `MAP (\cv:CL_ConstantVal. cv.name) formers = names` by
    (qunabbrev_tac `formers` >> qunabbrev_tac `names` >>
     simp [CL_BlockShape_formers_def,CL_BlockShape_memberNames_def,MAP_MAP_o,combinTheory.o_DEF]) >>
  `!n. MEM n names ==> CL_Env_findQ env n = NONE` by metis_tac [MEM_MAP] >>
  `!cv. MEM cv dcl ==> CL_Env_findQ env cv.name = NONE /\ MEM cv.name names` by
    metis_tac [MEM_MAP] >> ALL_TAC) >>
(qpat_x_assum `p1 = CL_BlockShape_withSort _ _` kall_tac >>
  qspecl_then [`p1`,`isRec`,`dcl`,`0`,`env`] strip_assume_tac CL_Model_consBlockInds_consts >>
  `env1.consts = new ++ env.consts /\ env1.tables = env.tables` by
    (qpat_x_assum `env1 = _` (fn th => REWRITE_TAC [th]) >>
     simp [CL_Model_consBlockInds_tables]) >>
  `(!n. CL_Env_findQ env1 n = NONE ==> CL_Env_findQ env n = NONE) /\
   (!n. IS_SOME (CL_Env_findQ env n) ==> IS_SOME (CL_Env_findQ env1 n))` by
    (qpat_x_assum `env1 = _` (fn th => REWRITE_TAC [th]) >>
     metis_tac [CL_Model_consBlockInds_findQ_none, CL_Model_consBlockInds_findQ_isSome_mono]) >>
  `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==>
      ?cbs es. CL_Expr_stripPis (d.nP + SND ctor) (FST ctor).type =
         SOME (cbs, CL_Expr_mkAppN (CL_Expr_const (CL_Model_BlockData_memberName d c)
            (MAP CL_Level_param (CL_BlockShape_lps p1))) (CL_structPsAt (SND ctor) d.nP ++ es)) /\
         LENGTH es = CL_Model_BlockData_nIdxAt d c` by
    (rpt strip_tac >>
     qpat_x_assum `CL_Model_BlockCtorsCore L envC _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Model_BlockCtorsCore_def]) >>
     qpat_x_assum `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> CL_Expr_constsResolve _ _ /\ _`
       (drule_then strip_assume_tac) >>
     qpat_x_assum `CL_Model_BlockCtorDataI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o SIMP_RULE std_ss [CL_Model_BlockCtorDataI_def, CL_Model_CtorDataI_def]) >>
     qexistsl_tac [`cbs`,`es`] >> ASM_REWRITE_TAC []) >>
  ALL_TAC) >>
(qpat_x_assum `env1 = _` (assume_tac o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >> qpat_x_assum `names = CL_BlockShape_memberNames p0` kall_tac >>
  qpat_x_assum `(CL_consBlockInds _ _ _ _ _).consts = _` kall_tac >>
  `!c. MEM c (REVERSE (FLAT (MAP (\g. MAP (\c. CL_ConstantInfo_ctorInfo (FST c) p1.nP (SND c) (FST g)) (SND g)) (CL_BlockShape_ctorGroups p1)))) ==>
     ?m j ctor. m < d.k /\ oEL j (d.ctorsM m) = SOME ctor /\
        c = CL_ConstantInfo_ctorInfo (FST ctor) p1.nP (SND ctor) (CL_Model_BlockData_memberName d m)` by
    KEEP [`LENGTH (CL_BlockShape_ctorGroups p1) = d.k`, `!c. c < d.k ==> oEL c (CL_BlockShape_ctorGroups p1) = _`]
      (gvs [MEM_FLAT, MEM_MAP, MEM_EL] >> first_x_assum (qspec_then `n` assume_tac) >> gvs [oEL_EQ_EL] >>
       qpat_x_assum `_ = EL n _` (assume_tac o GSYM) >> qexistsl_tac [`n`,`n'`] >> gvs [EL_MAP]) >>
  ALL_TAC) >>
(qabbrev_tac `cNew = REVERSE (FLAT (MAP (\g. MAP (\c. CL_ConstantInfo_ctorInfo (FST c) p1.nP (SND c) (FST g)) (SND g)) (CL_BlockShape_ctorGroups p1)))` >>
  `envC.consts = (cNew ++ new) ++ env.consts /\ envC.tables = env.tables` by
    (EXPAND "envC" >> EXPAND "cNew" >>
     KEEP [`env1.consts = _`, `env1.tables = _`]
       (simp [CL_Model_consBlockCtors_consts, CL_Model_consBlockCtors_tables])) >>
  `!c. MEM c (cNew ++ new) ==> CL_Env_findQ env (CL_ConstantInfo_name c) = NONE` by
    KEEP [`!c. MEM c cNew ==> _`, `!c. MEM c new ==> _`, `!cv. MEM cv dcl ==> _ /\ _`,
          `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> CL_Env_findQ env1 _ = NONE`,
          `!n. CL_Env_findQ env1 n = NONE ==> CL_Env_findQ env n = NONE`]
      (gvs [] >> res_tac >> gvs [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >> metis_tac []) >>
  `!n ci. CL_Env_findQ env n = SOME ci ==> CL_Env_findQ envC n = SOME ci` by
    (rpt strip_tac >>
     `envC = <|consts := (cNew ++ new) ++ env.consts; tables := env.tables|>` by
        KEEP [`envC.consts = _`, `envC.tables = _`] (simp [CL_Env_component_equality]) >>
     pop_assum SUBST1_TAC >>
     KEEP [`!c. MEM c (cNew ++ new) ==> _`, `CL_Env_findQ env n = SOME ci`]
       (irule CL_Model_findQ_append_of_fresh >> simp [])) >>
  `!n. IS_SOME (CL_Env_findQ env n) ==> FST mpC0' n = FST mp n` by
    KEEP [`!n. IS_SOME (CL_Env_findQ env n) ==> IS_SOME (CL_Env_findQ env1 n)`,
          `!n. IS_SOME (CL_Env_findQ env1 n) ==> FST mpC0' n = FST mpI n`,
          `!n. (!cvTb. MEM cvTb formers ==> n <> cvTb.name) ==> FST mpI n = FST mp n`,
          `!cv. MEM cv formers ==> CL_Env_findQ env cv.name = NONE`]
      (res_tac >> simp [] >> first_x_assum irule >> rpt strip_tac >> res_tac >> gvs []) >>
  ALL_TAC) >>
(`!c. MEM c (cNew ++ new) ==> !cv caps. c = CL_ConstantInfo_indInfo cv caps ==> MEM (CL_ConstantInfo_name c) names` by
    KEEP [`!c. MEM c cNew ==> _`, `!c. MEM c new ==> _`, `!cv. MEM cv dcl ==> _ /\ _`]
      (gvs [] >> res_tac >> gvs [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]) >>
  `!m. m < d.k ==> MEM (CL_Model_BlockData_memberName d m) names /\
         CL_Env_findQ env (CL_Model_BlockData_memberName d m) = NONE` by
    KEEP [`!c. CL_Model_BlockData_memberName d c = _`, `LENGTH d.memberNames = d.k`, `d.memberNames = names`,
          `!n. MEM n names ==> CL_Env_findQ env n = NONE`]
      (`MEM (CL_List_getD names m CL_Name_anonymous) names` suffices_by metis_tac [] >>
       gvs [CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_MEM]) >>
  `!c. MEM c (cNew ++ new) ==> !CC. IS_SOME (CL_Model_ctorEntry CC c) ==>
      MEM CC [] \/ CL_Env_findQ env CC = NONE \/
      ?cv caps. CL_Env_findQ env CC = SOME (CL_ConstantInfo_indInfo cv caps) /\ caps.all = []` by
    KEEP [`!c. MEM c cNew ==> _`, `!c. MEM c new ==> _`, `d.nP = p1.nP`,
          `!m. m < d.k ==> MEM (CL_Model_BlockData_memberName d m) names /\ _`,
          `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> ?cbs es. _`]
      (gvs [] >> res_tac >> gvs [CL_Model_ctorEntry_def] >>
       qpat_x_assum `!c j ctor. oEL j _ = SOME ctor ==> ?cbs es. _` drule >> strip_tac >>
       gvs [CL_Model_getAppFn_mkAppN_const, AllCaseEqs()] >>
       Cases_on `CL_Model_BlockData_memberName d m = CC` >> gvs [] >> metis_tac []) >>
  ALL_TAC) >>
(qspec_then `L` mp_tac CL_Model_lfpCover_append >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`env`,`envC`,`cNew ++ new`,`mp`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `mpC0'` mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`[]`,`names`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- SIMP_TAC (srw_ss()) [] >>
  impl_tac >- KEEP [`!n. MEM n names ==> CL_Env_findQ env n = NONE`] (simp []) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  qpat_x_assum `CL_Model_LfpCover L env (SND mp) [] ==> _` (fn th =>
     qpat_assum `CL_Model_LfpCover L env (SND mp) []` (assume_tac o MP th)) >>
  ALL_TAC) >>
(`!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> c < d.k` by
    KEEP [`CL_Model_BlockNamesOk d formers`, `LENGTH formers = d.k`]
      (fs [CL_Model_BlockNamesOk_def] >> metis_tac []) >>
  `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==>
      CL_Env_findQ envC (FST ctor).name =
        SOME (CL_ConstantInfo_ctorInfo (FST ctor) d.nP (SND ctor) (CL_Model_BlockData_memberName d c)) /\
      (FST ctor).levelParams = CL_BlockShape_lps p1` by
    KEEP [`CL_Model_BlockCtorsCore L envC _ _ _ _ _ _ _ d.k`, `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> c < d.k`]
      (`c < d.k` by metis_tac [] >>
       qpat_x_assum `CL_Model_BlockCtorsCore _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_BlockCtorsCore_def]) >>
       res_tac >> simp []) >>
  `!t. t < d.k ==> !psi rho. CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho ==>
        CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM t psi))) rho` by
    KEEP [`CL_Model_BlockCtorsStage _ _ _ _ _ _ _ _ _`, `0 < d.k`]
      (qpat_x_assum `CL_Model_BlockCtorsStage _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_BlockCtorsStage_def]) >>
       qpat_x_assum `!m. m < d.k ==> !psi rhop. CL_Semantics_Sat _ _ _ ==> !c. _` (qspec_then `0` mp_tac) >>
       fs [CL_Model_BlockData_params_def]) >>
  `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==>
      ~CL_Expr_hasFvar (FST ctor).type /\ CL_Expr_looseBVarsBounded 0 (FST ctor).type` by
    KEEP [`!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> CL_Env_findQ envC _ = _ /\ _`, `CL_Model_EnvModel L envC (FST mk)`]
      (res_tac >> imp_res_tac CL_Verify_EnvWF_1Theory.CL_Env_findQ_mem >>
       fs [CL_Model_EnvModel_def, CL_EnvWF_def] >> res_tac >>
       fs [CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def]) >>
  `CL_Model_BlockHoleCtxFacts L env1 (FST mpI) d (CL_BlockShape_lps p1) formers p1 isRec` by
    (qspec_then `L` mp_tac CL_Model_BlockCtorsCore_holeCtx >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`env1`,`FST mpI`] mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`d`,`CL_BlockShape_lps p1`,`formers`,`p1`,`isRec`,`AA`,`0`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- KEEP [`!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> CL_Env_findQ envC _ = _ /\ _`] (res_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> simp []) >>
  ALL_TAC) >>
(`p1.resSort = d.resSort /\ (!psi rhop. d.Phi psi rhop = CL_Model_LfpDatum_holeOp L (CL_Model_BlockData_toLfp d) psi rhop)` by
    (EXPAND "d" >> SIMP_TAC (srw_ss()) [CL_Model_blockDataOf_def, holeOp_withPhi] >>
     SIMP_TAC (srw_ss()) [CL_Model_BlockData_withPhi_def, CL_Model_blockDataPre_def]) >>
  `!c. c < d.k ==> oEL c (CL_BlockShape_memberCtors p1) = SOME (d.ctorsM c)` by
    KEEP [`!c. d.ctorsM c = _`, `LENGTH (CL_BlockShape_memberCtors p1) = d.k`]
      (simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM]) >>
  qspec_then `L` mp_tac CL_Model_blockHoleGrade_of_run >> IMP ACCT >>
  disch_then (qspecl_then [`env1`,`mpI`] mp_tac) >> IMP ACCT >>
  disch_then (qspecl_then [`FF`,`d`,`CL_BlockShape_lps p1`,`p1`,`isRec`,`p1`] mp_tac) >>
  IMP (ABBR "formers" >> ACCT) >> IMP (ABBR "formers" >> ACCT) >>
  disch_then (qspec_then `(kinds,nfs,pos)` mp_tac) >>
  IMP (SIMP_TAC std_ss [] >> ACCT) >>
  IMP (ABBR "names" >> ACCT) >> IMP (REWRITE_TAC []) >>
  IMP (SIMP_TAC (srw_ss()) [CL_BlockShape_formers_def]) >>
  IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP ACCT >>
  strip_tac >>
  ALL_TAC) >>
(`!psi c j fs. d.inj psi c j fs =
      if CL_Model_BlockData_w d psi = 0 then CL_SetTheory_pt L
      else CL_SetTheory_Tower_inj L j (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L]))` by
    (EXPAND "d" >> SIMP_TAC (srw_ss()) [CL_Model_blockDataOf_def] >>
     SIMP_TAC (srw_ss()) [CL_Model_BlockData_withPhi_def, CL_Model_BlockData_w_def]) >>
  `CL_Model_LfpClause L (FST mpC0') (CL_Model_BlockData_toLfp d)` by
    (qspec_then `L` mp_tac CL_Model_blockLfpClause_of_records >> IMP ACCT >>
     disch_then (qspecl_then [`envC`,`env1`,`FST mpC0'`] mp_tac) >> IMP ACCT >>
     disch_then (qspecl_then [`d`,`CL_BlockShape_lps p1`,`formers`,`p1`,`isRec`,`FF`,`AA`] mp_tac) >>
     IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP ACCT >>
     impl_tac >- (
       KEEP [`!psi c. c < CL_Model_BlockData_N d ==> _`, `CL_SetTheory L`]
        (`CL_SetTheory_InTupleSpaceU L ((CL_Model_BlockData_toLfp d).w psi) (CL_Model_BlockData_toLfp d).N
            (CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop) X` by metis_tac [CL_SetTheory_InTupleSpace_toU] >>
         first_x_assum (qspecl_then [`psi`,`c`] mp_tac) >>
         impl_tac >- fs [CL_Model_BlockData_toLfp_def] >>
         disch_then (qspec_then `j` mp_tac) >> impl_tac >- fs [CL_Model_BlockData_toLfp_def] >>
         strip_tac >> first_x_assum drule >> disch_then drule >> strip_tac >>
         fs [CL_Model_BlockData_toLfp_def])) >>
     simp []) >>
  ALL_TAC) >>
(`!mm. CL_Model_LfpDatum_member (CL_Model_BlockData_toLfp d) mm = CL_Model_BlockData_memberName d mm` by
    SIMP_TAC (srw_ss()) [CL_Model_LfpDatum_member_def, CL_Model_BlockData_toLfp_def, CL_Model_BlockData_memberName_def] >>
  `!c j. j < LENGTH (d.ctorsM c) ==> oEL j (d.ctorsM c) = SOME (EL j (d.ctorsM c)) /\
      (CL_Model_BlockData_toLfp d).ctorName c j = (FST (EL j (d.ctorsM c))).name` by
    SIMP_TAC (srw_ss()) [CL_Model_BlockData_toLfp_def, CL_List_getD_def, CL_Option_getD_def, oEL_THM] >>
  `!mm. mm < d.k ==> ?cvTb cvS. oEL mm formers = SOME cvTb /\ CL_Model_BlockData_memberName d mm = cvTb.name /\
      CL_Env_findQ envC cvTb.name = SOME (CL_ConstantInfo_indInfo cvS (CL_blockCapsAt p1 mm isRec)) /\
      CL_Model_FormerDeclared L envC (FST mpC0') cvS cvTb /\
      CL_Model_FormerData L envC (FST mpC0') cvTb (d.nP + CL_Model_BlockData_nIdxAt d mm) d.resSort (d.ppsM mm)` by
    KEEP [`!m. m < d.k ==> ?cv. oEL m formers = SOME cv`, `CL_Model_BlockNamesOk d formers`,
          `CL_Model_BlockCtorsCore L envC _ _ _ _ _ _ _ d.k`]
      (first_x_assum drule >> strip_tac >> qexists_tac `cv` >>
       fs [CL_Model_BlockNamesOk_def, CL_Model_BlockCtorsCore_def, CL_Model_FormerInEnv_def] >>
       res_tac >> metis_tac []) >>
  `(CL_Model_BlockData_toLfp d).k = d.k /\ (CL_Model_BlockData_toLfp d).N = d.k + d.nInst /\
   (!c. (CL_Model_BlockData_toLfp d).nctors c = LENGTH (d.ctorsM c)) /\
   (CL_Model_BlockData_toLfp d).names = d.memberNames /\
   (!psi. (CL_Model_BlockData_toLfp d).w psi = CL_Model_BlockData_w d psi) /\
   (!psi. (CL_Model_BlockData_toLfp d).params psi = CL_Model_BlockData_params d psi) /\
   (!mm psi. (CL_Model_BlockData_toLfp d).pars mm psi = TAKE d.nP (d.ppsM mm psi)) /\
   (!mm psi. (CL_Model_BlockData_toLfp d).ids mm psi = CL_Model_BlockData_IdsM d mm psi) /\
   (!psi c j. (CL_Model_BlockData_toLfp d).fields psi c j = CL_Model_BlockData_absF d psi c j)` by
    SIMP_TAC (srw_ss()) [CL_Model_BlockData_toLfp_def, CL_Model_BlockData_N_def] >>
  `CL_Model_LfpStored L envC (CL_Model_BlockData_toLfp d)` by
    (REWRITE_TAC [CL_Model_LfpStored_def] >> conj_tac
     >- KEEP [`(CL_Model_BlockData_toLfp d).k = d.k`, `!mm. CL_Model_LfpDatum_member _ mm = _`,
              `!mm. mm < d.k ==> ?cvTb cvS. _`]
          (gvs [] >> res_tac >> metis_tac [])
     >- KEEP [`!c. (CL_Model_BlockData_toLfp d).nctors c = _`, `!c j. j < LENGTH (d.ctorsM c) ==> _`,
              `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> CL_Env_findQ envC _ = _ /\ _`]
          (gvs [] >> res_tac >> gvs [] >> metis_tac [])) >>
  ALL_TAC) >>
(`!m cvTa. m < d.k ==> oEL m formers = SOME cvTa ==> cvTa.levelParams = CL_BlockShape_lps p1` by
    KEEP [`CL_Model_BlockCtorsStage _ _ _ _ _ _ _ _ _`]
      (fs [CL_Model_BlockCtorsStage_def] >> res_tac) >>
  `!c. c < d.k ==> !j ctor. oEL j (d.ctorsM c) = SOME ctor ==> !psi rho.
      CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho ==>
      CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.dsF c j psi))) rho` by
    KEEP [`CL_Model_BlockCtorsStage _ _ _ _ _ _ _ _ _`,
          `!t. t < d.k ==> !psi rho. CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho ==> _`]
      (qpat_x_assum `CL_Model_BlockCtorsStage _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_BlockCtorsStage_def]) >>
       metis_tac []) >>
  `!c. c < d.k ==> !j ctor. oEL j (d.ctorsM c) = SOME ctor ==>
      ?A1. CL_nestCanonCrest d.memberNames (MAP CL_Level_param (CL_BlockShape_lps p1)) d.nP (FST ctor).type = SOME A1 /\
           ~CL_Expr_nestOcc d.memberNames 0 0 A1` by
    (qspecl_then [`CL_fueledOps CL_CheckMode_verified FF`, `env1`, `CL_Env_findQ env1`, `p1`, `(kinds,nfs,pos)`]
       mp_tac CL_Model_canonOcc_of_positivity >>
     IMP (SIMP_TAC std_ss [] >> ACCT) >>
     disch_then (qspecl_then [`d`, `CL_BlockShape_lps p1`] mp_tac) >>
     IMP (ABBR "names" >> ACCT) >> IMP (REWRITE_TAC []) >> IMP ACCT >> IMP ACCT >>
     IMP (KEEP [`!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> CL_Env_findQ envC _ = _ /\ _`] (res_tac)) >>
     REWRITE_TAC []) >>
  `CL_Model_LfpCtorReads L (FST mpC0') envC (CL_Model_BlockData_toLfp d)` by
    (qspec_then `L` mp_tac CL_Model_blockCtorReads_of >> IMP ACCT >>
     disch_then (qspecl_then [`envC`,`FST mpC0'`] mp_tac) >> IMP ACCT >>
     disch_then (qspecl_then [`d`,`CL_BlockShape_lps p1`,`formers`,`p1`,`isRec`,`AA`] mp_tac) >>
     IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP ACCT >>
     IMP (KEEP [`!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> ~CL_Expr_hasFvar _ /\ _`] (res_tac)) >>
     IMP ACCT >> IMP ACCT >> REWRITE_TAC []) >>
  ALL_TAC) >>
(`CL_Model_LfpCaps L envC (CL_Model_BlockData_toLfp d)` by
   (REWRITE_TAC [CL_Model_LfpCaps_def] >> conj_tac
    >- KEEP [`(CL_Model_BlockData_toLfp d).k = d.k`, `!mm. CL_Model_LfpDatum_member _ mm = _`,
          `!mm. mm < d.k ==> ?cvTb cvS. _`, `CL_Model_BlockFormerFacts _ _ _ _ _ _ _ _`, `p1.resSort = d.resSort`,
          `!psi. (CL_Model_BlockData_toLfp d).w psi = _`, `!mm psi. (CL_Model_BlockData_toLfp d).pars mm psi = _`,
          `!mm psi. (CL_Model_BlockData_toLfp d).ids mm psi = _`, `CL_Model_BlockTablesStage _ _ _ _ _ _ _ _ _ _`]
       (gvs [] >> first_x_assum drule >> strip_tac >> qexistsl_tac [`cvS`,`CL_blockCapsAt p1 mm isRec`] >> simp [] >>
        conj_tac
        >- (rpt strip_tac >> fs [CL_Model_FormerDeclared_def]
            >- (fs [CL_formerZ_def, CL_formerDefHeaded_def] >> Cases_on `CL_formerResSort cvS.type` >> fs [CL_PropWhen_holds_def])
            >- (gvs [] >> fs [CL_Model_BlockFormerFacts_def] >> res_tac >> imp_res_tac CL_formerZ_of_stripPis >>
                gvs [CL_PropWhen_zeronessOf_sound, CL_Model_BlockData_w_def]))
        >- (rpt strip_tac >> fs [CL_Model_BlockData_IdsM_def, CL_Model_FormerData_def, CL_Model_BlockTablesStage_def] >>
            res_tac >> simp [LENGTH_TAKE_EQ]))
    >- KEEP [`(CL_Model_BlockData_toLfp d).k = d.k`, `!mm. CL_Model_LfpDatum_member _ mm = _`,
         `!c. (CL_Model_BlockData_toLfp d).nctors c = _`, `!c j. j < LENGTH (d.ctorsM c) ==> _`,
         `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> CL_Env_findQ envC _ = _ /\ _`,
         `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> ?cbs es. _`]
       (gvs [] >> res_tac >>
        qexistsl_tac [`FST (EL j (d.ctorsM c))`, `d.nP`, `SND (EL j (d.ctorsM c))`, `CL_Model_BlockData_memberName d c`] >>
        gvs [] >>
        qpat_x_assum `!c j. j < LENGTH _ ==> _` (drule_then strip_assume_tac) >>
        qpat_x_assum `!c j ctor. oEL j _ = SOME ctor ==> CL_Env_findQ _ _ = _ /\ _` (drule_then strip_assume_tac) >>
        qpat_x_assum `!c j ctor. oEL j _ = SOME ctor ==> ?cbs es. _` (drule_then strip_assume_tac) >>
        gvs [] >> ONCE_REWRITE_TAC [ADD_COMM] >> metis_tac [])) >>
  ALL_TAC) >>
(`CL_Model_LfpReads L (FST mpC0') envC (CL_Model_BlockData_toLfp d)` by
   (REWRITE_TAC [CL_Model_LfpReads_def] >>
    KEEP [`(CL_Model_BlockData_toLfp d).k = d.k`, `!mm. CL_Model_LfpDatum_member _ mm = _`,
          `!mm. mm < d.k ==> ?cvTb cvS. _`,
          `!psi. (CL_Model_BlockData_toLfp d).w psi = _`, `!mm psi. (CL_Model_BlockData_toLfp d).pars mm psi = _`,
          `!mm psi. (CL_Model_BlockData_toLfp d).ids mm psi = _`, `CL_Model_BlockTablesStage _ _ _ _ _ _ _ _ _ _`]
     (gvs [] >> first_x_assum drule >> strip_tac >> qexistsl_tac [`cvS`,`CL_blockCapsAt p1 mm isRec`] >>
      simp [CL_Model_BlockData_IdsM_def, CL_Model_BlockData_w_def] >>
      fs [CL_Model_FormerDeclared_def, CL_Model_FormerData_def, CL_Model_BlockTablesStage_def] >>
      rpt conj_tac >> rpt strip_tac >> gvs [] >>
      FIRST [qexistsl_tac [`d.ppsM mm psi`, `CL_Level_eval psi d.resSort`] >> simp [] >> NO_TAC,
             first_x_assum (qspec_then `psi` strip_assume_tac) >> qexists_tac `Ts` >> gvs [] >> NO_TAC,
             metis_tac []])) >>
  ALL_TAC) >>
(qabbrev_tac `DD = CL_Model_BlockData_toLfp d` >>
  `CL_Model_EnvModelM L envC (FST mk) (DD :: SND mk)` by
    KEEP [`CL_Model_EnvModelM L envC (FST mk) (SND mk)`, `FST mk = FST mpC0'`,
          `CL_Model_LfpClause _ _ DD`, `CL_Model_LfpStored _ _ DD`, `CL_Model_LfpReads _ _ _ DD`,
          `CL_Model_LfpCtorReads _ _ _ DD`, `CL_Model_LfpCaps _ _ DD`]
      (fs [CL_Model_EnvModelM_def] >> metis_tac []) >>
  `!m. m < d.k ==> CL_List_getD (CL_BlockShape_memberCtors p1) m [] = (CL_List_getD p1.members m CL_instInhabitedMemberShape).ctors` by
    KEEP [`d.k = LENGTH p1.members`]
      (simp [CL_BlockShape_memberCtors_def, CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_MAP]) >>
  `ALL_DISTINCT (CL_BlockShape_lps p1)` by
    KEEP [`CL_checkBlockTele_CheckM _ env p0.nP ms0 = _`, `p0.members = ms0::rest`,
          `!ms. MEM ms p0.members ==> ms.cvT.levelParams = CL_BlockShape_lps p0`, `CL_BlockShape_lps p1 = CL_BlockShape_lps p0`]
      (imp_res_tac CL_Model_checkBlockTele_nodup >> gvs []) >>
  `!psi. LENGTH (CL_Model_BlockData_params d psi) = d.nP` by
    KEEP [`CL_Model_BlockCtorsStage _ _ _ _ _ _ _ _ _`, `0 < d.k`]
      (fs [CL_Model_BlockCtorsStage_def, CL_Model_BlockData_params_def]) >>
  `CL_Model_LfpOwn envC DD` by
    (EXPAND "DD" >>
     qspecl_then [`envC`,`d`,`CL_BlockShape_memberCtors p1`,`CL_BlockShape_lps p1`] mp_tac CL_Model_blockLfpOwn >>
     IMP ACCT >>
     IMP (KEEP [`!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> ?cbs es. _`, `!c. d.ctorsM c = _`]
            (gvs [MEM_EL] >> first_x_assum (qspecl_then [`m`,`n`,`EL n (d.ctorsM m)`] mp_tac) >>
             simp [oEL_THM] >> strip_tac >> simp [CL_Model_getAppFn_mkAppN_const])) >>
     IMP (KEEP [`!mm. mm < d.k ==> ?cvTb cvS. _`, `CL_Model_BlockFormerFacts _ _ _ _ _ _ _ _`, `d.nP = p1.nP`,
                `!m. m < d.k ==> CL_List_getD (CL_BlockShape_memberCtors p1) m [] = _`]
            (first_x_assum drule >> strip_tac >> first_x_assum drule >> strip_tac >>
             qexistsl_tac [`cvS`, `CL_blockCapsAt p1 m isRec`] >>
             fs [CL_Model_blockCapsAt_nparams, CL_Model_blockCapsAt_ctors, CL_Model_FormerDeclared_def,
                 CL_Model_BlockFormerFacts_def] >> res_tac >> simp [])) >>
     IMP ACCT >> IMP ACCT >>
     IMP (KEEP [`!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> CL_Env_findQ envC _ = _ /\ _`] (res_tac >> simp [])) >>
     IMP (KEEP [`!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> ?cbs es. _`, `!c. d.ctorsM c = _`,
                `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> CL_Env_findQ envC _ = _ /\ _`,
                `CL_Model_BlockCtorsStage _ _ _ _ _ _ _ _ _`]
            (gvs [MEM_EL] >>
             first_x_assum (qspecl_then [`m`,`n`,`EL n (d.ctorsM m)`] mp_tac) >> simp [oEL_THM] >> strip_tac >>
             first_x_assum (qspecl_then [`m`,`n`,`EL n (d.ctorsM m)`] mp_tac) >> simp [oEL_THM] >> strip_tac >>
             qexistsl_tac [`cbs`, `CL_structPsAt (SND (EL n (CL_List_getD (CL_BlockShape_memberCtors p1) m []))) d.nP ++ es`] >>
             simp [] >>
             fs [CL_Model_BlockCtorsStage_def, CL_structPsAt_def, LENGTH_COUNT_LIST])) >>
     REWRITE_TAC []) >>
  ALL_TAC) >>
(qabbrev_tac `mpC = CL_Model_EnvModelM_addLfp L envC mk DD` >>
  `FST mpC = FST mk /\ SND mpC = DD :: SND mk` by (EXPAND "mpC" >> SIMP_TAC (srw_ss()) [CL_Model_EnvModelM_addLfp_def]) >>
  `CL_Model_LfpCover L envC (SND mpC) []` by
    (EXPAND "mpC" >>
     qspec_then `L` mp_tac CL_Model_LfpCover_addLfp_to >> IMP ACCT >>
     disch_then (qspecl_then [`envC`,`mk`] mp_tac) >> IMP ACCT >>
     disch_then (qspecl_then [`names`,`[]`] mp_tac) >> IMP ACCT >>
     disch_then (qspec_then `DD` mp_tac) >>
     IMP (qpat_x_assum `FST mk = _` SUBST1_TAC >> ACCT) >> IMP ACCT >>
     IMP (qpat_x_assum `FST mk = _` SUBST1_TAC >> ACCT) >>
     IMP (qpat_x_assum `FST mk = _` SUBST1_TAC >> ACCT) >> IMP ACCT >>
     IMP (KEEP [`DD.names = _`, `d.memberNames = names`, `ALL_DISTINCT names`] (gvs [])) >>
     IMP (KEEP [`DD.names = _`, `DD.k = _`, `LENGTH d.memberNames = d.k`] (gvs [])) >>
     IMP (KEEP [`DD.names = _`, `DD.k = _`, `d.memberNames = names`, `!mm. CL_Model_LfpDatum_member DD mm = _`,
                `!mm. mm < d.k ==> ?cvTb cvS. _`, `Abbrev (names = _)`]
            (gvs [] >> first_x_assum drule >> strip_tac >> gvs [CL_Model_blockCapsAt_all])) >>
     IMP ACCT >>
     IMP (KEEP [`DD.names = _`, `d.memberNames = names`] (gvs [FILTER_EQ_NIL, EVERY_MEM])) >>
     IMP (KEEP [`DD.N = _`, `DD.k = _`, `d.nInst = 0`] (gvs [])) >>
     REWRITE_TAC []) >>
  ALL_TAC) >>
(`!n ci. CL_Env_findQ env1 n = SOME ci ==> CL_Env_findQ envC n = SOME ci` by
    (rpt strip_tac >>
     `envC = <|consts := cNew ++ env1.consts; tables := env1.tables|>` by
        (EXPAND "envC" >> EXPAND "cNew" >>
         SIMP_TAC (srw_ss()) [CL_Env_component_equality, CL_Model_consBlockCtors_consts, CL_Model_consBlockCtors_tables]) >>
     pop_assum SUBST1_TAC >>
     KEEP [`!c. MEM c cNew ==> _`, `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> CL_Env_findQ env1 _ = NONE`,
           `CL_Env_findQ env1 n = SOME ci`]
       (irule CL_Model_findQ_append_of_fresh >> rw [] >> res_tac >>
        gvs [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >> metis_tac [])) >>
  `!cv. MEM cv formers ==> ?cvS. MEM cvS dcl /\ cvS.name = cv.name` by
    KEEP [`!m cv. oEL m formers = SOME cv ==> ?cvS. _`]
      (`?i. i < LENGTH formers /\ cv = EL i formers` by metis_tac [MEM_EL] >>
       first_x_assum (qspecl_then [`i`,`cv`] mp_tac) >> impl_tac >- simp [oEL_EQ_EL] >>
       rw [oEL_EQ_EL] >> qexists_tac `EL i dcl` >> simp [EL_MEM]) >>
  qspec_then `L` mp_tac CL_Model_lfpCover_formers >> IMP ACCT >>
  disch_then (qspecl_then [`env`,`mp`] mp_tac) >> IMP ACCT >>
  disch_then (qspecl_then [`env1`,`p1`,`isRec`,`dcl`] mp_tac) >>
  IMP (qpat_assum `Abbrev (env1 = _)` (ACCEPT_TAC o REWRITE_RULE [markerTheory.Abbrev_def])) >>
  disch_then (qspec_then `mpI` mp_tac) >> IMP ACCT >>
  IMP (KEEP [`!cv. MEM cv dcl ==> _ /\ _`] (res_tac)) >>
  IMP (KEEP [`!n. (!cvTb. MEM cvTb formers ==> n <> cvTb.name) ==> FST mpI n = FST mp n`,
             `!cv. MEM cv formers ==> ?cvS. MEM cvS dcl /\ cvS.name = cv.name`]
        (first_x_assum irule >> metis_tac [])) >>
  disch_then (qspec_then `names` mp_tac) >>
  IMP (KEEP [`!cv. MEM cv dcl ==> _ /\ _`] (res_tac)) >> IMP ACCT >> IMP ACCT >>
  strip_tac >>
  ALL_TAC) >>
(`CL_Model_FormersModelAt L env1 names envC mpC d (CL_BlockShape_lps p1) formers p1 isRec` by
    (REWRITE_TAC [CL_Model_FormersModelAt_def] >> qexists_tac `mk'` >> rpt conj_tac
     >- ACCT >- ACCT >- ACCT
     >- KEEP [`SND mpC = _`, `SND mk = SND mp`, `SND mk' = SND mp`] (gvs [])
     >- KEEP [`FST mpC = _`, `FST mk = FST mpC0'`, `FST mk' = FST mpI`,
              `!n. IS_SOME (CL_Env_findQ env1 n) ==> FST mpC0' n = FST mpI n`] (gvs [])
     >- KEEP [`SND mpC = _`, `SND mk = SND mp`, `SND mk' = SND mp`, `Abbrev (DD = _)`]
          (gvs [markerTheory.Abbrev_def])
     >- KEEP [`FST mk' = FST mpI`, `CL_Model_BlockHoleCtxFacts _ _ _ _ _ _ _ _`] (gvs [])
     >- (rpt strip_tac >>
         `!n. IS_SOME (CL_Env_findQ env1 n) ==> FST mk' n = FST mpC n` by
           KEEP [`FST mpC = _`, `FST mk = FST mpC0'`, `FST mk' = FST mpI`,
                 `!n. IS_SOME (CL_Env_findQ env1 n) ==> FST mpC0' n = FST mpI n`] (gvs []) >>
         `CL_Verify_denote (FST mpC) env1 psi dd e = SOME ea` by metis_tac [CL_Verify_denote_acval_congr] >>
         `envC.tables = env1.tables` by KEEP [`envC.tables = _`, `env1.tables = _`] (gvs []) >>
         qspecl_then [`env1`,`envC`,`FST mpC`,`psi`] mp_tac CL_Verify_denote_envExtend_mono_ok >>
         IMP (KEEP [`!n ci. CL_Env_findQ env1 n = SOME ci ==> CL_Env_findQ envC n = SOME ci`]
                (simp [CL_Verify_FindPreserved_def])) >>
         IMP (KEEP [`!n ci. CL_Env_findQ env1 n = SOME ci ==> CL_Env_findQ envC n = SOME ci`]
                (simp [CL_Verify_LitGuardsMono_def] >>
                 metis_tac [CL_Model_natLitSupported_mono_of_keep, CL_Model_strLitSupported_mono_of_keep])) >>
         IMP (KEEPN [`!n ci. CL_Env_findQ env1 n = SOME ci ==> CL_Env_findQ envC n = SOME ci`, `envC.tables = env1.tables`]
                (ntac 2 strip_tac >> qspecl_then [`env1`,`envC`] mp_tac CL_Verify_findProjQ_mono_of_tables >>
                 simp [CL_Verify_FindPreserved_def])) >>
         disch_then irule >> first_assum ACCEPT_TAC)) >>
  `CL_Model_BlockOverEnv envC names` by
    (REWRITE_TAC [CL_Model_BlockOverEnv_def] >> qexists_tac `env` >> rpt conj_tac
     >- KEEP [`CL_Model_EnvModel L env (FST mp) /\ _`] (fs [CL_Model_EnvModel_def])
     >- KEEP [`!n. MEM n names ==> CL_Env_findQ env n = NONE`] (res_tac)
     >- (rpt strip_tac >>
         `envC = <|consts := (cNew ++ new) ++ env.consts; tables := env.tables|>` by
            KEEP [`envC.consts = _`, `envC.tables = _`] (simp [CL_Env_component_equality]) >>
         pop_assum SUBST_ALL_TAC >>
         KEEP [`CL_Env_findQ _ n = SOME ci`, `!c. MEM c cNew ==> _`, `!c. MEM c new ==> _`, `d.nP = p1.nP`,
               `!m. m < d.k ==> MEM (CL_Model_BlockData_memberName d m) names /\ _`,
               `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> ?cbs es. _`]
          (fs [CL_Model_findQ_append] >>
           Cases_on `FIND (\x. CL_ConstantInfo_name x = n) (cNew ++ new)` >> fs [] >>
           imp_res_tac find_some_mem_local >> fs [] >> res_tac >> gvs [] >>
           `SND ctor + p1.nP = d.nP + SND ctor` by simp [] >> pop_assum SUBST1_TAC >>
           qpat_x_assum `!c j ctor. oEL j _ = SOME ctor ==> ?cbs es. _` drule >> strip_tac >>
           DISJ2_TAC >> qexists_tac `cbs` >> simp [CL_Model_getAppFn_mkAppN_const]))) >>
  ALL_TAC) >>
(`!e0. (CL_mkFEnv e0).env = e0` by SIMP_TAC (srw_ss()) [CL_mkFEnv_def, CL_FEnv_ofParts_def, LET_THM] >>
  `!(x:CL_ConstantVal). MEM x formers ==> ~MEM x.name CL_reservedBasisNames` by
    KEEP [`CL_Model_BlockFormerFacts _ _ _ _ _ _ _ _`]
      (`?i. i < LENGTH formers /\ x = EL i formers` by metis_tac [MEM_EL] >>
       `oEL i formers = SOME x` by simp [oEL_EQ_EL] >>
       fs [CL_Model_BlockFormerFacts_def] >> res_tac >> gvs []) >>
  `CL_Model_NatFacts env1` by
    (irule CL_Model_NatFacts_append >> qexistsl_tac [`env`, `new`] >> rpt conj_tac >> TRY ACCT >>
     KEEP [`!c. MEM c new ==> _`, `!cv. MEM cv dcl ==> ?cvB. MEM cvB formers /\ _`,
           `!(x:CL_ConstantVal). MEM x formers ==> ~MEM x.name CL_reservedBasisNames`]
       (res_tac >> gvs [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >> res_tac >>
        metis_tac [CL_Model_nat_names_of_unreserved])) >>
  `envC.consts = cNew ++ env1.consts` by KEEP [`envC.consts = _`, `env1.consts = _`] (gvs []) >>
  `CL_Verify_EnvExt env1 envC` by
    (REWRITE_TAC [CL_Verify_EnvExt_def] >> rpt conj_tac
     >- first_assum ACCEPT_TAC
     >- (ntac 2 strip_tac >> qspecl_then [`env1`,`envC`,`cNew`] mp_tac CL_Model_findTable_of_added >>
         impl_tac >- ACCT >> impl_tac >- KEEP [`envC.tables = _`, `env1.tables = _`] (gvs []) >>
         disch_then drule >> simp [])
     >- (qspec_then `L` mp_tac CL_Model_EnvModelM_storedFacts >> IMP ACCT >>
         disch_then (qspecl_then [`env1`,`mk'`] mp_tac) >> IMP ACCT >> IMP ACCT >> simp [])) >>
  `!g. MEM g (CL_BlockShape_ctorGroups p1) ==> !c. MEM c (SND g) ==>
      CL_Env_findQ env1 (FST c).name = NONE /\
      !CC. IS_SOME (CL_Model_ctorEntry CC (CL_ConstantInfo_ctorInfo (FST c) p1.nP (SND c) (FST g))) ==>
           MEM CC (CL_BlockShape_memberNames p1)` by
    (ABBR "names" >>
     KEEPN [`LENGTH (CL_BlockShape_ctorGroups p1) = d.k`, `!c. c < d.k ==> oEL c (CL_BlockShape_ctorGroups p1) = _`,
           `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> CL_Env_findQ env1 _ = NONE`, `d.nP = p1.nP`,
           `!m. m < d.k ==> MEM (CL_Model_BlockData_memberName d m) names /\ _`,
           `!c j ctor. oEL j (d.ctorsM c) = SOME ctor ==> ?cbs es. _`]
       (rpt (gen_tac ORELSE disch_tac) >>
        `?m. m < d.k /\ g = EL m (CL_BlockShape_ctorGroups p1)` by metis_tac [MEM_EL] >>
        `oEL m (CL_BlockShape_ctorGroups p1) = SOME (CL_Model_BlockData_memberName d m, d.ctorsM m)` by metis_tac [] >>
        `g = (CL_Model_BlockData_memberName d m, d.ctorsM m)` by gvs [oEL_EQ_EL] >>
        qpat_x_assum `g = EL _ _` kall_tac >> qpat_x_assum `g = (_,_)` SUBST_ALL_TAC >> fs [] >>
        `?j. oEL j (d.ctorsM m) = SOME c` by (fs [MEM_EL, oEL_EQ_EL] >> metis_tac []) >>
        conj_tac >- metis_tac [] >>
        rpt strip_tac >> gvs [CL_Model_ctorEntry_def] >>
        `SND c + p1.nP = d.nP + SND c` by simp [] >> fs [] >>
        qpat_x_assum `!c j ctor. oEL j _ = SOME ctor ==> ?cbs es. _` drule >> strip_tac >>
        gvs [CL_Model_getAppFn_mkAppN_const, AllCaseEqs()] >>
        Cases_on `CL_Model_BlockData_memberName d m = CC` >> gvs [] >> metis_tac [])) >>
  ALL_TAC) >>
(`CL_ClassEnvAgree (CL_fueledOps CL_CheckMode_verified FF) p1 (CL_mkFEnv env1) (CL_mkFEnv envC)` by
    (REWRITE_TAC [CL_ClassEnvAgree_def, CL_mkFEnv_findQ, CL_Model_targetCtorsOf_mkFEnv] >>
     rpt gen_tac >> ntac 2 strip_tac >>
     `CL_Env_findQ envC II = SOME (CL_ConstantInfo_indInfo cv caps)` by metis_tac [] >>
     rpt conj_tac
     >- simp []
     >- (qspecl_then [`env1`, `p1.nP`, `CL_BlockShape_ctorGroups p1`, `CL_BlockShape_memberNames p1`] mp_tac
           CL_Model_nestContainer_consBlockCtors >> ABBR "envC" >> impl_tac >- ACCT >>
         disch_then drule >> disch_then drule >> simp [])
     >- (simp [] >> irule CL_Model_familyTelescope_ext >> conj_tac >> TRY ACCT >>
         KEEP [`CL_Env_findQ env1 II = SOME _`, `CL_Model_EnvModel L env1 (FST mk')`]
           (imp_res_tac CL_Verify_EnvWF_1Theory.CL_Env_findQ_mem >>
            fs [CL_Model_EnvModel_def, CL_EnvWF_def] >> res_tac >>
            fs [CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def]))) >>
  `CL_FEnv_findQ (CL_mkFEnv env1) = CL_Env_findQ env1` by simp [FUN_EQ_THM, CL_mkFEnv_findQ] >>
  qspecl_then [`CL_CheckMode_verified`, `FF`, `CL_mkFEnv env1`, `env1`, `CL_mkFEnv envC`, `p1`,
               `CL_blockNestedBit p1 kinds`, `pos`, `block`, `out`] mp_tac CL_genRecRun_of >>
  IMP (simp [CL_FEnv_ok_mkFEnv]) >> IMP (simp [CL_FEnv_ok_mkFEnv]) >> IMP ACCT >>
  disch_then (qspecl_then [`ctx`, `holes`, `rd`, `Ms`, `st`] mp_tac) >>
  IMP (simp []) >> IMP ACCT >> IMP ACCT >>
  IMP (KEEP [`CL_checkBlockRec_CheckM _ envC _ _ _ _ _ _ _ = _`] (fs [CL_checkBlockRec_CheckM_def])) >>
  strip_tac >> PairCases_on `R` >>
  qpat_x_assum `CL_GenRecRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (assume_tac o SIMP_RULE std_ss []) >>
  ALL_TAC) >>
(`CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC)` by
    KEEP [`FST mpC = _`, `SND mpC = _`, `CL_Model_EnvModel L envC (FST mk)`, `CL_Model_EnvModelM L envC (FST mk) (DD::SND mk)`] (gvs []) >>
  `CL_Model_GenRecCtx L FF block envC env1 p1 out mpC d isRec AA kinds nfs pos` by
    (REWRITE_TAC [CL_Model_GenRecCtx_def] >> rpt conj_tac
     >- ACCT
     >- (qpat_assum `Abbrev (envC = _)` (ACCEPT_TAC o REWRITE_RULE [markerTheory.Abbrev_def]))
     >- SIMP_TAC (srw_ss()) [CL_BlockShape_memberCtors_def, MAP_MAP_o, combinTheory.o_DEF]
     >- (ABBR "names" >> ACCT)
     >- (ABBR "formers" >> ACCT)
     >- (ABBR "formers" >> ACCT)
     >- (ABBR "formers" >> KEEP [`FST mpC = _`, `FST mk = FST mpC0'`, `CL_Model_BlockCtorsCore L envC (FST mpC0') _ _ _ _ _ _ _`] (gvs []))
     >- KEEP [`!c. c < d.k ==> oEL c (CL_BlockShape_memberCtors p1) = _`, `LENGTH (CL_BlockShape_memberCtors p1) = d.k`] (gvs [])
     >- (qexistsl_tac [`pk`, `uOf`, `ppsOf`] >> qpat_assum `Abbrev (d = _)` (ACCEPT_TAC o REWRITE_RULE [markerTheory.Abbrev_def]))
     >- KEEP [`SND mpC = _`, `Abbrev (DD = _)`] (gvs [markerTheory.Abbrev_def])
     >- ACCT
     >- (ABBR "names" >> ABBR "formers" >> ACCT)
     >- (ABBR "names" >> ACCT)
     >- metis_tac []
     >- ACCT) >>
  ALL_TAC) >>
(`CL_genRecCheck_CheckM (CL_fueledOps CL_CheckMode_verified FF) (CL_mkFEnv envC) p1 (CL_blockNestedBit p1 kinds)
      ctx.params st.ctorNfs rd Ms block = CL_Except_ok out` by
    KEEP [`CL_checkBlockRec_CheckM _ envC _ _ _ _ _ _ _ = _`] (fs [CL_checkBlockRec_CheckM_def]) >>
  qspecl_then [`CL_CheckMode_verified`, `CL_mkFEnv envC`] mp_tac CL_Cached_genRecCheck_outCv >>
  IMP (simp [CL_FEnv_ok_mkFEnv]) >> disch_then (drule_then strip_assume_tac) >>
  `!(g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). MEM g out ==> ~MEM (FST g).name CL_reservedBasisNames` by
    KEEP [`LENGTH out = LENGTH p1.recs`, `!i rc oo. oEL i p1.recs = SOME rc ==> _`, `p1.recs = p0.recs`,
          `!rc. MEM rc p0.recs ==> ~MEM rc.cvR.name CL_reservedBasisNames`]
      (`?i. i < LENGTH out /\ g = EL i out` by metis_tac [MEM_EL] >>
       first_x_assum (qspecl_then [`i`, `EL i p1.recs`, `g`] mp_tac) >>
       impl_tac >- gvs [oEL_EQ_EL] >> impl_tac >- gvs [oEL_EQ_EL] >> strip_tac >>
       fs [LET_THM] >>
       `(FST g).name = (EL i p1.recs).cvR.name` by (qpat_x_assum `FST g = _` (fn th => ONCE_REWRITE_TAC [th]) >> simp []) >>
       `MEM (EL i p0.recs) p0.recs` by (irule EL_MEM >> gvs []) >> res_tac >> gvs []) >>
  `!(g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). MEM g out ==> CL_Env_findQ envC (FST g).name = NONE` by KEEP [`CL_genRecCheck_CheckM _ (CL_mkFEnv envC) _ _ _ _ _ _ _ = _`] (imp_res_tac CL_genRecCheck_out_fresh >> fs []) >>
  `!(g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). MEM g out ==> ~CL_reservedRecName (FST g).name` by KEEP [`CL_genRecCheck_CheckM _ (CL_mkFEnv envC) _ _ _ _ _ _ _ = _`] (assume_tac (Q.INST [`env` |-> `envC`] CL_FEnv_ok_mkFEnv) >> drule_all CL_Cached_genRecCheck_out_unreserved >> simp []) >>
  `CL_EnvWF (CL_consBlockRecsT p1 0 (CL_streamRecs p1.recs out) envC)` by
    (qspecl_then [`FF`, `env1`, `envC`] mp_tac CL_Semantics_declBlockRun_recsWF >>
     IMP (KEEP [`CL_Model_EnvModel L envC (FST mk)`] (fs [CL_Model_EnvModel_def])) >>
     disch_then irule >> KEEP [`CL_blockNestCtx_CheckM _ _ = _`, `CL_checkBlockClasses_CheckM _ _ _ _ = _`, `CL_checkBlockRec_CheckM _ envC _ _ _ _ _ _ _ = _`, `CL_streamRecsCheck_CheckM _ _ _ _ = _`] (metis_tac [])) >>
  `CL_Model_BlockRecStagedT L envC p1 out mpC` by
    (qspec_then `L` mp_tac CL_Model_genRecStage >> IMP ACCT >>
     disch_then (qspecl_then [`FF`, `block`, `envC`, `env1`, `p1`, `out`, `mpC`, `d`, `isRec`, `AA`, `kinds`, `nfs`, `pos`] mp_tac) >>
     IMP ACCT >> IMP ACCT >> IMP (KEEP [`p1.recs = p0.recs`, `!rc. MEM rc p0.recs ==> _`] (gvs [])) >> simp []) >>
  `CL_Model_BlockRecStagedAt L envC (CL_consBlockRecsT p1 0 (CL_streamRecs p1.recs out) envC) mpC` by
    (qspec_then `L` mp_tac CL_Model_blockRecStagedAt_stored >> IMP ACCT >>
     disch_then (qspecl_then [`envC`, `mpC`] mp_tac) >> IMP ACCT >>
     disch_then (qspecl_then [`p1`, `out`, `FF`] mp_tac) >>
     IMP (KEEP [`CL_Model_BlockRecStagedT _ _ _ _ _`] (fs [CL_Model_BlockRecStagedT_def])) >>
     IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP ACCT >> simp []) >>
  ALL_TAC) >>
(qspecl_then [`p1`,`0`,`CL_streamRecs p1.recs out`,`envC`] strip_assume_tac CL_Model_consBlockRecsT_consts >>
  `(CL_consBlockRecsT p1 0 (CL_streamRecs p1.recs out) envC).tables = envC.tables` by
    SIMP_TAC (srw_ss()) [CL_Model_consBlockRecsT_tables] >>
  qabbrev_tac `envR = CL_consBlockRecsT p1 0 (CL_streamRecs p1.recs out) envC` >>
  qpat_x_assum `CL_Model_BlockRecStagedAt L envC envR _` (strip_assume_tac o REWRITE_RULE [CL_Model_BlockRecStagedAt_def]) >>
  rename1 `CL_Model_EnvModel L envR (FST mpR0)` >>
  `CL_Model_BlockTablesCore L envC (FST mpC) d (CL_BlockShape_lps p1) formers p1 isRec AA` by
    (qspec_then `L` mp_tac CL_Model_blockTablesCore_of >> IMP ACCT >>
     disch_then (qspecl_then [`envC`,`FST mpC`] mp_tac) >> IMP ACCT >>
     disch_then (qspecl_then [`d`,`CL_BlockShape_lps p1`,`formers`,`p1`,`isRec`,`AA`] mp_tac) >> IMP ACCT >>
     IMP (KEEP [`FST mpC = _`, `FST mk = FST mpC0'`, `CL_Model_BlockCtorsCore L envC (FST mpC0') _ _ _ _ _ _ d.k`] (gvs [])) >>
     simp []) >>
  `CL_Model_BlockTablesCore L envR (FST mpR0) d (CL_BlockShape_lps p1) formers p1 isRec AA` by
    (qspec_then `L` mp_tac CL_Model_BlockTablesCore_consRecs >> IMP ACCT >>
     disch_then (qspecl_then [`envC`,`envR`,`FST mpC`] mp_tac) >> IMP ACCT >>
     disch_then (qspec_then `FST mpR0` mp_tac) >> IMP ACCT >>
     disch_then (qspecl_then [`d`,`CL_BlockShape_lps p1`,`formers`,`p1`,`isRec`,`AA`] mp_tac) >>
     IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP ACCT >> simp []) >>
  qspec_then `L` mp_tac CL_Model_lfpCover_append >> IMP ACCT >>
  disch_then (qspecl_then [`envC`,`envR`,`new'`,`mpC`] mp_tac) >> IMP ACCT >>
  disch_then (qspec_then `mpR0` mp_tac) >> IMP ACCT >>
  disch_then (qspecl_then [`[]`,`[]`] mp_tac) >>
  IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP (simp []) >> IMP (simp []) >>
  IMP (KEEP [`!c. MEM c new' ==> _`] (rw [] >> res_tac >> gvs [])) >>
  IMP (KEEP [`!c. MEM c new' ==> _`] (rw [] >> res_tac >> gvs [CL_Model_ctorEntry_def])) >>
  strip_tac >>
  ALL_TAC) >>
(`d.nIdxs = CL_BlockShape_nIdxs p1` by
    (EXPAND "d" >> SIMP_TAC (srw_ss()) [CL_Model_blockDataOf_def, CL_Model_BlockData_withPhi_def, CL_Model_blockDataPre_def]) >>
  `!c e. oEL c p1.members = SOME e ==> 0 + c < d.k /\ e.cvT.name = CL_Model_BlockData_memberName d (0 + c) /\
      e.declared.name = e.cvT.name /\ e.nIdx = CL_Model_BlockData_nIdxAt d (0 + c) /\ e.ctors = d.ctorsM (0 + c)` by
    KEEP [`d.k = LENGTH p1.members`, `!c. CL_Model_BlockData_memberName d c = _`, `Abbrev (names = _)`,
          `d.nIdxs = CL_BlockShape_nIdxs p1`, `!c. d.ctorsM c = _`, `p1.members = p0.members`,
          `!ms. MEM ms p0.members ==> CL_MemberAt FF env p0.nP ms`]
      (fs [markerTheory.Abbrev_def] >> gvs [oEL_EQ_EL] >>
       simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_MAP, CL_BlockShape_memberNames_def,
             CL_BlockShape_nIdxs_def, CL_BlockShape_memberCtors_def, CL_Model_BlockData_nIdxAt_def] >>
       metis_tac [EL_MEM, CL_MemberAt_def]) >>
  ALL_TAC) >>
(`!t. MEM t Q ==> CL_checkStructProjTable_CheckM t envC = CL_Except_ok () /\ CL_Env_findTableQ envR t.structName = NONE` by
    KEEPN [`CL_checkBlockTables_CheckM envC Q = _`, `!n c. CL_Env_findQ envC n = SOME c ==> CL_Env_findQ envR n = SOME c`,
           `envR.tables = envC.tables`]
      (rpt strip_tac >> `CL_checkStructProjTable_CheckM t envC = CL_Except_ok ()` by metis_tac [CL_checkBlockTables_inv] >>
       simp [] >> drule CL_checkStructProjTable_inv >> strip_tac >>
       Cases_on `CL_Env_findQ envC t.structName` >> fs [CL_Env_findTableQ_def] >> res_tac >> fs []) >>
  `ALL_DISTINCT (MAP (\x. x.cvT.name) p1.members)` by
    KEEP [`ALL_DISTINCT names`, `Abbrev (names = _)`] (fs [markerTheory.Abbrev_def, CL_BlockShape_memberNames_def]) >>
  qspec_then `L` mp_tac CL_Model_stageBlockTables >> IMP ACCT >>
  disch_then (qspecl_then [`FF`,`d`,`CL_BlockShape_lps p1`,`formers`,`p1`,`p1`,`isRec`,`AA`,`env1`,
     `\m. CL_List_getD (CL_List_getD sortsss m []) 0 []`] mp_tac) >>
  IMP ACCT >> IMP ACCT >> IMP (REWRITE_TAC []) >> IMP ACCT >>
  disch_then (qspecl_then [`envC`,`[]`,`p1.members`,`Q`,`0`,`envR`,`mk''`] mp_tac) >>
  IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP ACCT >> IMP ACCT >>
  IMP (KEEP [`FST mk'' = FST mpR0`, `CL_Model_BlockTablesCore L envR (FST mpR0) _ _ _ _ _ _`] (gvs [])) >>
  strip_tac >>
  qpat_x_assum `CL_Model_CoverTo _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [CL_Model_CoverTo_def]) >>
  rename1 `CL_Model_EnvModel L (CL_Env_pushDelta envR [] Q) (FST mpF)` >>
  qexists_tac `mpF` >> qpat_x_assum `env2 = _` SUBST1_TAC >> rpt conj_tac
  >- ACCT >- ACCT
  >- KEEP [`CL_Model_LfpCover L envC (SND mpC) []`, `CL_Model_LfpCover L envC (SND mpC) [] ==> _`,
           `CL_Model_LfpCover L envR (SND mk'') [] ==> _`] (metis_tac [])
  >- KEEP [`!n ci. CL_Env_findQ env n = SOME ci ==> CL_Env_findQ envC n = SOME ci`,
           `!n c. CL_Env_findQ envC n = SOME c ==> CL_Env_findQ envR n = SOME c`,
           `CL_Model_CoverRel _ envR _ (FST mk'') (FST mpF)`, `FST mk'' = FST mpR0`,
           `!n. IS_SOME (CL_Env_findQ envC n) ==> FST mpR0 n = FST mpC n`, `FST mpC = FST mk`, `FST mk = FST mpC0'`,
           `!n. IS_SOME (CL_Env_findQ env n) ==> FST mpC0' n = FST mp n`]
      (fs [CL_Model_CoverRel_def, IS_SOME_EXISTS, PULL_EXISTS] >> metis_tac []))
QED

