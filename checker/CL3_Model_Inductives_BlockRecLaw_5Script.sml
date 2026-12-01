Theory CL3_Model_Inductives_BlockRecLaw_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_EnvModel
  CLT_Model_Env_Laws CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_Denote_OpenVars CLT_Verify_Level CLT3_Kernel_Env CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CL3_Model_Inductives_BlockStageRec_1 CL3_Model_Inductives_BlockStageRec_2
  CL3_Model_Inductives_BlockStageRec_3 CL3_Model_Inductives_BlockStageRec_4
  CL3_Model_Inductives_BlockStageRec_5 CL3_Model_Inductives_BlockStageRec_6 CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2
  CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3
  CL3_Model_Inductives_BlockRecMem_4 CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2
  CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_BlockRecLaw_1 CL3_Model_Inductives_BlockRecLaw_2
  CL3_Model_Inductives_BlockRecLaw_3 CL3_Model_Inductives_BlockRecLaw_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.recRules_consBlockRecsR_of  Model_Inductives_BlockRecLaw.lean:415 *)
Theorem CL_Model_recRules_consBlockRecsR_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (envC:CL_Env) (acv:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          MEM r rs ==> CL_Env_findQ envC (FST r).name = NONE) ==>
       (!(n:CL_Name).
          (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             MEM r rs ==> n <> (FST r).name) ==>
          acv n = FST mpC n) ==>
       (!(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L (CL_consBlockRecsR R q 0 rs envC) m3 ==>
          m3 = acv ==>
          (!(phi:CL_Name -> num).
             (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                oEL j rs = SOME r ==>
                (!(rl:CL_RecRule).
                   MEM rl (SND (R j r)) ==>
                   CL_Model_RecRuleLaw L (CL_consBlockRecsR R q 0 rs envC) m3 phi (FST r).name (FST r)
                     (CL_BlockShape_majorIdxAt q j)
                     (CL_BlockShape_rulePrefixAt q j)
                     (FST (R j r))
                     rl)) ==>
             CL_Model_RecRules L (CL_consBlockRecsR R q 0 rs envC) m3 phi)))
Proof
  rpt strip_tac >> simp [CL_Model_RecRules_def] >> rpt strip_tac >>
  drule CL_Model_findQ_consBlockRecsR_inv >> simp [] >> strip_tac
  >- metis_tac [CL_Model_recRuleLaw_consBlockRecsR_prefix] >>
  gvs [] >> metis_tac []
QED
