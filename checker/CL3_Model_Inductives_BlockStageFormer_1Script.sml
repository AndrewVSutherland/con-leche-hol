Theory CL3_Model_Inductives_BlockStageFormer_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CLT_Term_Syntax CL_Semantics_Sat_1 CLT_Semantics_Sat CLT_SetTheory_Core
  CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockParamFrame_of_sat  Model_Inductives_BlockStageFormer.lean:53 *)
Theorem CL_Model_blockParamFrame_of_sat:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nP:num) (pps:CL_Term_Term list) (Ids:CL_Term_Term list).
       Ids = DROP nP pps ==>
       (!(rho:num -> 'V).
          CL_Semantics_Sat L (REVERSE pps) rho ==>
          CL_Semantics_Sat L (REVERSE (TAKE nP pps)) (CL_Semantics_shiftE (LENGTH Ids) 0 rho) /\
          CL_Semantics_SpineFit L (CL_Semantics_shiftE (LENGTH Ids) 0 rho) Ids
            (CL_Semantics_frameIdx (LENGTH Ids) rho)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_then SUBST1_TAC >> gen_tac >> disch_tac >>
  qpat_x_assum `CL_Semantics_Sat L (REVERSE pps) rho`
    (assume_tac o SUBS [Q.SPECL [`pps`, `nP`] CL_Model_reverse_map_take_drop]) >>
  REWRITE_TAC [CL_Semantics_shiftE_zero, CL_Semantics_frameIdx_eq_reverse_map] >>
  conj_tac
  >- (qpat_x_assum `CL_SetTheory L` (fn hL =>
        qpat_x_assum `CL_Semantics_Sat L _ rho` (fn hSat =>
          mp_tac (Q.SPEC `LENGTH (REVERSE (DROP nP (pps:CL_Term_Term list)))`
            (MATCH_MP (MATCH_MP CL_Semantics_Sat_drop hL) hSat)))) >>
      PURE_REWRITE_TAC [DROP_LENGTH_APPEND] >> simp [LENGTH_REVERSE]) >>
  qpat_x_assum `CL_SetTheory L` (fn hL =>
    match_mp_tac (Q.SPECL [`DROP nP pps`, `REVERSE (TAKE nP pps)`, `rho`]
      (MATCH_MP CL_Model_spineFit_of_sat hL))) >>
  FIRST_ASSUM ACCEPT_TAC
QED
