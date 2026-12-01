Theory CL3_Model_Inductives_BlockRecLaw_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_EnvModel
  CLT_Model_Env_Laws CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_Denote_OpenVars CLT_Verify_Level CLT3_Kernel_Env CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CL_Kernel_ExprOps_1 CL3_Model_Inductives_BlockStageRec_1
  CL3_Model_Inductives_BlockStageRec_2 CL3_Model_Inductives_BlockStageRec_3
  CL3_Model_Inductives_BlockStageRec_4 CL3_Model_Inductives_BlockStageRec_5
  CL3_Model_Inductives_BlockStageRec_6 CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2
  CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5
  CL3_Semantics_Tower_BlockRecTower_6 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3
  CL3_Verify_Inductives_BlockWF_4 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2
  CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_BlockRecLaw_1
  CL3_Model_Inductives_BlockRecLaw_2 CL3_Model_Inductives_BlockRecLaw_3 CL3_Model_Inductives_BlockRecLaw_4
  CL3_Model_Inductives_BlockRecLaw_5 CL3_Model_Inductives_BlockRecLaw_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.spineFit_blockRecTy  Model_Inductives_BlockRecLaw.lean:464 *)
Theorem CL_Model_spineFit_blockRecTy:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num).
          CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
          (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL i rs = SOME r ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V) (ws:CL_Term_Term list) (rest:CL_Term_Term) (TVa:CL_Term_Term).
                CL_Verify_denote (FST mpC) envC psi 0 (FST r).type = SOME TVa ==>
                LENGTH ws = CL_BlockShape_majorIdxAt p i + 1 ==>
                CL_Model_TeleFitPA L rho TVa ws rest ==>
                CL_Semantics_SpineFit L rho (CL_Model_blockRecRdsAV (FST mpC) envC p rs psi i)
                  (MAP (CL_Semantics_interp L rho) ws)))))
Proof
  rpt strip_tac >>
  mp_tac (Q.SPEC `L` CL_Model_recStage_tyPis) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (mp_tac o Q.SPECL [`envC`, `mpC`]) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (mp_tac o Q.SPECL [`p`, `rs`, `FF`]) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (mp_tac o Q.SPECL [`i`, `r`]) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (strip_assume_tac o Q.SPEC `psi`) >>
  `TVa = CL_Semantics_mkPisAV (CL_Model_blockRecRdsAV (FST mpC) envC p rs psi i)
            (CL_Model_blockRecConclAV (FST mpC) envC p rs psi i)` by fs [] >>
  drule_then irule CL_Model_spineFit_of_teleFitPA >>
  conj_tac
  >- (qpat_x_assum `LENGTH ws = _` (fn hws =>
        qpat_x_assum `LENGTH (CL_Model_blockRecRdsAV _ _ _ _ _ _) = _`
          (fn hds => ACCEPT_TAC (TRANS hws (SYM hds))))) >>
  qexistsl_tac [`CL_Model_blockRecConclAV (FST mpC) envC p rs psi i`, `rest`] >>
  qpat_x_assum `TVa = CL_Semantics_mkPisAV _ _` SUBST_ALL_TAC >>
  first_assum ACCEPT_TAC
QED
