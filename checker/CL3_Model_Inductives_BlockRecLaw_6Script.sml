Theory CL3_Model_Inductives_BlockRecLaw_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_EnvModel
  CLT_Model_Env_Laws CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_Denote_OpenVars CLT_Verify_Level CLT3_Kernel_Env CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CL_Model_OpenedCtx_1 CL3_Model_Inductives_BlockStageRec_1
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
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Model_IndStageKit_1
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10
  CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2 CL3_Model_IndTele_1
  CL3_Model_IndFrame_1 CL3_Model_IndFrame_2 CL3_Model_Inductives_BlockRecLaw_1
  CL3_Model_Inductives_BlockRecLaw_2 CL3_Model_Inductives_BlockRecLaw_3 CL3_Model_Inductives_BlockRecLaw_4
  CL3_Model_Inductives_BlockRecLaw_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.spineFit_of_teleFitPA  Model_Inductives_BlockRecLaw.lean:452 *)
Theorem CL_Model_spineFit_of_teleFitPA:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(pds:CL_Term_Term list) (b:CL_Term_Term) (rho:num -> 'V) (ws:CL_Term_Term list) (rest:CL_Term_Term).
       LENGTH ws = LENGTH pds ==>
       CL_Model_TeleFitPA L rho (CL_Semantics_mkPisAV pds b) ws rest ==>
       CL_Semantics_SpineFit L rho pds (MAP (CL_Semantics_interp L rho) ws))
Proof
  rpt strip_tac >>
  `CL_Model_PiTeleAV (LENGTH pds) (CL_Semantics_mkPisAV pds b)
     (REVERSE pds) b` by
    metis_tac [CL_Model_piTeleAV_of_stripPisAV, CL_Model_stripPisAV_mkPisAV] >>
  qpat_x_assum `CL_SetTheory L` (fn hL =>
    qspecl_then [`pds`, `ws`, `rho`] (fn hsp =>
      qpat_x_assum `LENGTH ws = LENGTH pds` (fn hlen =>
        qspecl_then [`LENGTH pds`, `CL_Semantics_mkPisAV pds b`, `REVERSE pds`, `b`]
          (fn h => qpat_x_assum `CL_Model_PiTeleAV _ _ _ _` (fn ht =>
            qspecl_then [`ws`, `rho`, `rest`] (fn hc =>
              qpat_x_assum `CL_Model_TeleFitPA _ _ _ _ _` (fn hf =>
                ACCEPT_TAC (MP (MP hsp hlen) (MP (MP hc hlen) hf))))
              (MP h ht)))
          (MATCH_MP CL_Model_teleFitPA_to_chain hL)))
      (MATCH_MP CL_Model_spineFit_of_chain hL))
QED
