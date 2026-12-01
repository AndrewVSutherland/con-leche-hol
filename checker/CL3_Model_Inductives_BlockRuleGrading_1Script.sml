Theory CL3_Model_Inductives_BlockRuleGrading_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Model_Env_Laws CLT_Semantics_Interp
  CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote_VClosed CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_SetTheory_Derive_Pt CL_Model_OpenedCtx_1
  CL_Semantics_Kit_1 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Verify_Denote_TeleOpen_1 CL3_Model_IndFrame_1 CL3_Model_IndFrame_2 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_StructRecKit_1
  CL3_Model_Inductives_StructRecKit_2 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Model_IndTele_1
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
  CL3_Model_Inductives_BlockRecPreRun_17
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem grading_getD_EL[local]:
  !xs n d. n < LENGTH xs ==> CL_List_getD xs n d = EL n xs
Proof
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM]
QED

Theorem grading_getD_reverse[local]:
  !xs n d. n < LENGTH xs ==>
    CL_List_getD (REVERSE xs) (LENGTH xs - (n + 1)) d = CL_List_getD xs n d
Proof
  rpt strip_tac >>
  `LENGTH xs - (n + 1) < LENGTH xs` by numLib.DECIDE_TAC >>
  `PRE (LENGTH xs - (LENGTH xs - (n + 1))) = n` by numLib.DECIDE_TAC >>
  simp [grading_getD_EL, EL_REVERSE]
QED

(* Lean: ConLeche.Model.teleFitPA_mkPisAV_of_spineFit  Model_Inductives_BlockRuleGrading.lean:43 *)
Theorem CL_Model_teleFitPA_mkPisAV_of_spineFit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(pds:CL_Term_Term list) (b:CL_Term_Term) (rho:num -> 'V) (ws:CL_Term_Term list).
       LENGTH ws = LENGTH pds ==>
       CL_Semantics_SpineFit L rho pds (MAP (CL_Semantics_interp L rho) ws) ==>
       (?(rest:CL_Term_Term). CL_Model_TeleFitPA L rho (CL_Semantics_mkPisAV pds b) ws rest))
Proof
  rpt strip_tac >>
  `CL_Model_PiTeleAV (LENGTH pds) (CL_Semantics_mkPisAV pds b) (REVERSE pds) b`
    by simp [CL_Model_piTeleAV_of_stripPisAV, CL_Model_stripPisAV_mkPisAV] >>
  qexists_tac `CL_Term_Term_instSeq ws (LENGTH pds - 1) b` >>
  drule CL_Model_teleFitPA_of_tower >>
  disch_then (qspecl_then [`LENGTH pds`, `CL_Semantics_mkPisAV pds b`, `REVERSE pds`, `b`] mp_tac) >>
  simp [] >> disch_then (qspecl_then [`ws`, `rho`] mp_tac) >> simp [] >>
  disch_then match_mp_tac >> rpt strip_tac >>
  asm_simp_tac bool_ss [grading_getD_reverse] >>
  drule CL_Semantics_FixKI_spineFit_getD_mem' >>
  disch_then (qspecl_then [`rho`, `pds`, `MAP (CL_Semantics_interp L rho) ws`, `n`] mp_tac) >>
  simp [CL_Model_chain_def, CL_Model_consN_eq_consList, MAP_TAKE,
        grading_getD_reverse, grading_getD_EL, EL_MAP]
QED

(* Lean: ConLeche.Model.spineFit_frame_of_bounded  Model_Inductives_BlockRuleGrading.lean:69 *)
Theorem CL_Model_spineFit_frame_of_bounded:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Ds:CL_Term_Term list).
       (!(l:num). l < LENGTH Ds ==> CL_Term_Term_bvarsBelow l (CL_List_getD Ds l CL_Term_instInhabitedTerm)) ==>
       (!(sigma:num -> 'V) (sigma':num -> 'V) (vs:'V list).
          CL_Semantics_SpineFit L sigma Ds vs ==> CL_Semantics_SpineFit L sigma' Ds vs))
Proof
  rpt strip_tac >>
  `LENGTH vs = LENGTH Ds` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  irule CL_Model_spineFit_of_getD >> simp [] >> rpt strip_tac >>
  `LENGTH (TAKE r vs) = r` by (irule LENGTH_TAKE >> numLib.DECIDE_TAC) >>
  sg `CL_Semantics_interp L (CL_Semantics_consList (TAKE r vs) sigma')
        (CL_List_getD Ds r CL_Term_instInhabitedTerm) =
      CL_Semantics_interp L (CL_Semantics_consList (TAKE r vs) sigma)
        (CL_List_getD Ds r CL_Term_instInhabitedTerm)`
  >- (drule CL_Semantics_interp_congr_below >>
      disch_then (qspecl_then [`CL_List_getD Ds r CL_Term_instInhabitedTerm`,
        `r`, `CL_Semantics_consList (TAKE r vs) sigma'`,
        `CL_Semantics_consList (TAKE r vs) sigma`] match_mp_tac) >>
      simp [] >> rpt strip_tac >>
      drule CL_Semantics_consList_getD_of_lt >> disch_then (fn th => simp [th])) >>
  asm_rewrite_tac [] >> metis_tac [CL_Semantics_FixKI_spineFit_getD_mem']
QED
