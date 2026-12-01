Theory CL3_Model_Inductives_BlockModelRecords_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Semantics_Sat CLT_SetModel_TupleTower CLT_SetTheory_Core
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Pt CLT_Term_Syntax CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr CLT_Semantics_Interp
  CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_BlockInstall CL_SetTheory_Derive_Pt_1 CLT_SetTheory_Derive_Pair
  CLT_SetTheory_Derive_Omega CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_LfpHoleOp_1 CL3_Model_Env_LfpHoleOp_2 CL3_Model_Env_LfpHoleOp_3
  CL3_Model_Env_LfpHoleOp_4 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3 CL3_Model_Inductives_BlockStageCtors_4 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TaggedSum_1
  CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_BlockTower_1
  CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_4
  CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6 CL3_Semantics_Tower_BlockTower_7
  CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9 CL3_Semantics_Tower_BlockTower_10
  CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12 CL3_Semantics_Tower_BlockTower_13
  CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15 CL3_Semantics_Tower_BlockTower_16
  CL3_Semantics_Tower_BlockTower_17 CL3_Model_Inductives_BlockLfpHoles_1 CL3_Model_Inductives_BlockLfpHoles_2
  CL3_Model_Inductives_BlockHoleFold_1 CL3_Model_Inductives_BlockHoleFold_2
  CL3_Model_Inductives_BlockHoleFold_3 CL3_Model_Inductives_BlockHoleFold_4
  CL3_Model_Inductives_BlockHoleFold_5 CL3_Model_Inductives_BlockHoleFold_6 CL3_Model_Inductives_BlockAbsRead_1
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_BlockData_1
  CL3_Model_Inductives_BlockData_2 CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2
  CL3_Model_Inductives_BlockModelRecords_1 CL3_Model_Inductives_BlockModelRecords_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockResIdxFit_of_records  Model_Inductives_BlockModelRecords.lean:235 *)
Theorem CL_Model_blockResIdxFit_of_records:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (envI:CL_Env) (mo:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envC mo ==>
       (!(d:'V CL_Model_BlockData) (lps:CL_Name list) (formers:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool) (FF:num) (A:num -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_BlockNamesOk d formers ==>
          CL_Model_BlockCtorsStage L FF d lps formers p1 isRec A envI ==>
          CL_Model_BlockCtorsCore L envC mo d lps formers p1 isRec A d.k ==>
          d.nInst = 0 ==>
          0 < d.k ==>
          (!(psi:CL_Name -> num) (rhop:num -> 'V).
             d.Phi psi rhop = CL_Model_LfpDatum_holeOp L (CL_Model_BlockData_toLfp d) psi rhop) ==>
          CL_Model_BlockModelAt L envC mo d.memberNames d ==>
          CL_Model_LfpResIdxFit L (CL_Model_BlockData_toLfp d)))
Proof
  rpt strip_tac
  >> `CL_Model_BlockData_N d = d.k` by simp [CL_Model_BlockData_N_def]
  >> `CL_Model_BlockHoleFacts L envC mo d lps` by
       metis_tac [CL_Model_blockHoleFacts_of_stage]
  >> `!c psi. c < d.k ==> mo (CL_Model_BlockData_memberName d c) psi = A c psi` by
       (fs [CL_Model_BlockNamesOk_def, CL_Model_BlockCtorsCore_def]
        >> rpt strip_tac
        >> `oEL c formers = SOME (EL c formers)` by simp [oEL_THM]
        >> metis_tac [])
  >> simp [CL_Model_LfpResIdxFit_def]
  >> rpt gen_tac >> strip_tac
  >> `CL_Model_LfpDatum_carrier L (CL_Model_BlockData_toLfp d) psi rhop =
        CL_Semantics_blockFamG L d.k (CL_Model_BlockData_w d psi) rhop
          (\c. d.uM c psi) (\c. CL_Model_BlockData_IdsM d c psi)
          (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi)` by
       (`CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop =
           CL_Semantics_blockIdx L (\c. d.uM c psi) rhop (\c. CL_Model_BlockData_IdsM d c psi)` by
          simp [FUN_EQ_THM, CL_Model_LfpDatum_idx_def, CL_Semantics_blockIdx_def,
                CL_Model_BlockData_toLfp_def]
        >> simp [CL_Model_LfpDatum_carrier_def, CL_Semantics_blockFamG_def]
        >> qpat_x_assum `!ps rp. d.Phi ps rp = _` (mp_tac o Q.SPECL [`psi`, `rhop`])
        >> simp [CL_Model_LfpDatum_holeOp_def, CL_Model_BlockData_toLfp_def])
  >> asm_rewrite_tac []
  >> rpt strip_tac
  >> `c < CL_Model_BlockData_N d` by fs [CL_Model_BlockData_toLfp_def]
  >> `CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop` by
       fs [CL_Model_BlockData_toLfp_def]
  >> irule CL_Model_blockResIdxFit_lfp
  >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- fs [CL_Model_BlockModelAt_def]
  >- (qexists_tac `A` >> conj_tac
      >- (rpt strip_tac
          >> irule CL_Model_blockOverride
          >> metis_tac [])
      >- fs [CL_Model_BlockCtorsStage_def])
  >- fs [CL_Model_BlockCtorsStage_def]
  >- (qexistsl_tac [`envC`, `lps`, `mo`] >> simp [])
  >- (simp [CL_Semantics_BlockIdxOk_def]
      >> metis_tac [CL_Model_BlockCtorsStage_idxOkAt])
  >- fs [CL_Model_BlockCtorsStage_def]
QED

(* Lean: ConLeche.Model.blockLfpClause_of_records  Model_Inductives_BlockModelRecords.lean:277 *)
Theorem CL_Model_blockLfpClause_of_records:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (envI:CL_Env) (mo:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envC mo ==>
       (!(d:'V CL_Model_BlockData) (lps:CL_Name list) (formers:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool) (FF:num) (A:num -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_BlockNamesOk d formers ==>
          CL_Model_BlockCtorsStage L FF d lps formers p1 isRec A envI ==>
          CL_Model_BlockCtorsCore L envC mo d lps formers p1 isRec A d.k ==>
          d.nInst = 0 ==>
          0 < d.k ==>
          (!(psi:CL_Name -> num) (rhop:num -> 'V).
             d.Phi psi rhop = CL_Model_LfpDatum_holeOp L (CL_Model_BlockData_toLfp d) psi rhop) ==>
          (!(psi:CL_Name -> num) (c:num) (j:num) (fs:'V list).
             d.inj psi c j fs =
               (if CL_Model_BlockData_w d psi = 0 then
                  CL_SetTheory_pt L
                else
                  CL_SetTheory_Tower_inj L j (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])))) ==>
          (!(psi:CL_Name -> num) (rhop:num -> 'V).
             CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
             CL_Model_BlockData_w d psi <> 0 ==>
             (!(X:num -> 'V).
                CL_SetTheory_InTupleSpace L ((CL_Model_BlockData_toLfp d).w psi)
                  (CL_Model_BlockData_toLfp d).N
                  (CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop)
                  X ==>
                (!(c:num).
                   c < (CL_Model_BlockData_toLfp d).N ==>
                   (!(j:num).
                      j < (CL_Model_BlockData_toLfp d).nctors c ==>
                      CL_Semantics_FieldsOkB L ((CL_Model_BlockData_toLfp d).w psi)
                        (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop X)
                        ((CL_Model_BlockData_toLfp d).fields psi c j))))) ==>
          CL_Model_LfpClause L mo (CL_Model_BlockData_toLfp d)))
Proof
  rpt strip_tac
  >> `CL_Model_BlockModelAt L envC mo d.memberNames d` by
       metis_tac [CL_Model_blockModelAt_of_records]
  >> `CL_Model_BlockHoleFacts L envC mo d lps` by
       metis_tac [CL_Model_blockHoleFacts_of_stage]
  >> `CL_Model_LfpResIdxFit L (CL_Model_BlockData_toLfp d)` by
       metis_tac [CL_Model_blockResIdxFit_of_records]
  >> `!psi. CL_Model_BlockData_w d psi <> 0 ==>
        !c j fs. d.inj psi c j fs <> CL_SetTheory_pt L` by
       (gen_tac >> disch_tac >> rpt gen_tac
        >> qpat_x_assum `!ps c j fs. d.inj ps c j fs = _`
             (fn th => simp [th, CL_SetTheory_Tower_inj_def, CL_SetTheory_spair_eq_kpair])
        >> metis_tac [CL_SetTheory_pt_ne_kpair])
  >> `!psi psi'. CL_Model_BlockData_w d psi <> 0 ==>
        CL_Model_BlockData_w d psi' <> 0 ==>
        !c j fs. d.inj psi c j fs = d.inj psi' c j fs` by
       (rpt strip_tac
        >> qpat_x_assum `!ps c j fs. d.inj ps c j fs = _` (fn th => simp [th]))
  >> irule CL_Model_BlockModelAt_toLfp
  >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >> metis_tac []
QED
