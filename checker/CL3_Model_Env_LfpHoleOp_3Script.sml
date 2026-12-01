Theory CL3_Model_Env_LfpHoleOp_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CLT_Semantics_Interp CLT_SetTheory_Core CLT_SetModel_TupleTower CL_Semantics_Interp_1 CLT_Term_Syntax
  CLT_Verify_Denote CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Graphs CL_Semantics_BasisOk_1
  CLT_Semantics_Tower_TowerKit CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2
  CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5
  CL3_Semantics_Tower_BlockTower_6 CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8
  CL3_Semantics_Tower_BlockTower_9 CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11
  CL3_Semantics_Tower_BlockTower_12 CL3_Semantics_Tower_BlockTower_13 CL3_Semantics_Tower_BlockTower_14
  CL3_Semantics_Tower_BlockTower_15 CL3_Semantics_Tower_BlockTower_16 CL3_Semantics_Tower_BlockTower_17
  CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Model_Env_LfpHoleOp_1 CL3_Model_Env_LfpHoleOp_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.LfpDatum.holeTmFrame  Model_Env_LfpHoleOp.lean:108 *)
Definition CL_Model_LfpDatum_holeTmFrame_def:
  (CL_Model_LfpDatum_holeTmFrame : 'V CL_SetTheory_ops -> 'V CL_Model_LfpDatum -> (CL_Name -> num) -> (num -> 'V) -> 'V -> 'V -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (D:'V CL_Model_LfpDatum)
    (psi:CL_Name -> num)
    (rhop:num -> 'V)
    (t:'V)
    (Y:'V) =
    CL_Semantics_substE L (CL_Semantics_holeTau D.k (CL_Model_LfpDatum_holeTm D psi)) 0
      (CL_Semantics_cons t (CL_Semantics_cons Y rhop))
End

(* Lean: ConLeche.Model.LfpDatum.interp_holeTm  Model_Env_LfpHoleOp.lean:115 *)
Theorem CL_Model_LfpDatum_interp_holeTm:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V) (m:num).
       (D.u m psi <> 0 ==> CL_Semantics_FieldsBound L (D.u m psi) rhop (D.ids m psi)) ==>
       (!(t:'V) (Y:'V).
          CL_Semantics_interp L (CL_Semantics_cons t (CL_Semantics_cons Y rhop))
            (CL_Model_LfpDatum_holeTm D psi m) =
            CL_Model_holeFam L rhop (D.ids m psi)
              (\(is:'V list).
                 CL_SetTheory_app L (CL_SetTheory_Tower_projS L m Y) (CL_Semantics_tupW L (D.u m psi) is))))
Proof
  rpt strip_tac >>
  `CL_Semantics_shiftE 2 0 (CL_Semantics_cons t (CL_Semantics_cons Y rhop)) = rhop` by
    simp [SIMP_RULE (srw_ss ()) [] (Q.SPECL [`x`,`1`] CL_Semantics_shiftE_succ_cons),
          SIMP_RULE (srw_ss ()) [] (Q.SPECL [`x`,`0`] CL_Semantics_shiftE_succ_cons),
          CL_Semantics_shiftE_zero_zero] >>
  simp [CL_Model_LfpDatum_holeTm_def, CL_Semantics_holeTmAV_def,
        CL_Model_interp_mkLamsAV_holeFam, CL_Model_holeFam_liftFields] >>
  drule_then irule CL_Model_holeFam_congr >>
  simp [] >> rpt strip_tac >>
  rename1 `CL_Semantics_SpineFit L rhop (D.ids m psi) vs` >>
  `LENGTH vs = LENGTH (D.ids m psi)` by drule_then (drule_then ACCEPT_TAC) CL_Semantics_SpineFit_length_eq >>
  `CL_Semantics_consList vs (CL_Semantics_cons t (CL_Semantics_cons Y rhop))
     (LENGTH (D.ids m psi) + 1) = Y` by
    qpat_x_assum `LENGTH vs = _` (fn h =>
      ACCEPT_TAC (REWRITE_RULE [h] (Q.SPECL [`rhop`,`vs`,`t`,`Y`] CL_Semantics_Xframe_X))) >>
  `CL_Semantics_SpineFit L (CL_Semantics_cons t (CL_Semantics_cons Y rhop))
     (CL_Semantics_liftFields 2 0 (D.ids m psi)) vs` by
    simp [CL_Semantics_spineFit_liftFields] >>
  `(D.u m psi <> 0 ==> CL_Semantics_FieldsBound L (D.u m psi)
     (CL_Semantics_cons t (CL_Semantics_cons Y rhop))
     (CL_Semantics_liftFields 2 0 (D.ids m psi)))` by
    simp [CL_Semantics_fieldsBound_liftFields] >>
  simp [CL_Semantics_interp_app, CL_Semantics_projNV_interp,
        CL_Semantics_interp_bvar, CL_Semantics_mkTowerGo_interp,
        CL_Semantics_tupW_def]
QED

(* Lean: ConLeche.Model.LfpDatum.holeTmFrame_eq  Model_Env_LfpHoleOp.lean:140 *)
Theorem CL_Model_LfpDatum_holeTmFrame_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V) (t:'V) (Y:'V).
       CL_Model_LfpDatum_holeTmFrame L D psi rhop t Y =
         CL_Semantics_consList
           (MAP
              (\(m:num).
                 CL_Semantics_interp L (CL_Semantics_cons t (CL_Semantics_cons Y rhop))
                   (CL_Model_LfpDatum_holeTm D psi m))
              (COUNT_LIST D.k))
           rhop)
Proof
  rpt strip_tac >> simp [CL_Model_LfpDatum_holeTmFrame_def] >>
  drule_then irule CL_Semantics_substE_holeTau >> simp []
QED

(* Lean: ConLeche.Model.LfpDatum.holeTmFrame_frame  Model_Env_LfpHoleOp.lean:147 *)
Theorem CL_Model_LfpDatum_holeTmFrame_frame:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V) (X:num -> 'V) (t:'V) (Y:'V).
       (!(m:num). m < D.k ==> X m = CL_SetTheory_Tower_projS L m Y) ==>
       (!(m:num). m < D.k ==> D.u m psi <> 0 ==> CL_Semantics_FieldsBound L (D.u m psi) rhop (D.ids m psi)) ==>
       CL_Model_LfpDatum_holeTmFrame L D psi rhop t Y = CL_Model_LfpDatum_frame L D psi rhop X)
Proof
  rpt strip_tac >>
  simp [CL_Model_LfpDatum_holeTmFrame_eq, CL_Model_LfpDatum_frame_def] >>
  AP_THM_TAC >> AP_TERM_TAC >> irule MAP_CONG >>
  simp [MEM_COUNT_LIST] >> rpt strip_tac >>
  `D.u x psi <> 0 ==> CL_Semantics_FieldsBound L (D.u x psi) rhop (D.ids x psi)` by
    metis_tac [] >>
  simp [CL_Model_LfpDatum_interp_holeTm, CL_Model_LfpDatum_holeVal_def]
QED

(* Lean: ConLeche.Model.LfpDatum.HoleTmOk  Model_Env_LfpHoleOp.lean:163 *)
Definition CL_Model_LfpDatum_HoleTmOk_def:
  (CL_Model_LfpDatum_HoleTmOk : 'V CL_SetTheory_ops -> 'V CL_Model_LfpDatum -> (CL_Name -> num) -> (num -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (D:'V CL_Model_LfpDatum)
    (psi:CL_Name -> num)
    (rhop:num -> 'V) <=>
    !(m:num). m < D.k ==> D.u m psi <> 0 ==> CL_Semantics_FieldsBound L (D.u m psi) rhop (D.ids m psi)
End
