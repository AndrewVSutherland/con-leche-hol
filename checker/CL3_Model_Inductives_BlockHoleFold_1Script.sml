Theory CL3_Model_Inductives_BlockHoleFold_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CLT_Term_Syntax CLT_Verify_Denote CLT_Kernel_Name CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_Semantics_WellDenoted CLT_Term_Subst
  CLT_Semantics_Sat CLT_SetTheory_Core CLT_Semantics_Tower_TowerKit CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3
  CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6
  CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9
  CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12
  CL3_Semantics_Tower_BlockTower_13 CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15
  CL3_Semantics_Tower_BlockTower_16 CL3_Semantics_Tower_BlockTower_17 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_LfpHoleOp_1 CL3_Model_Env_LfpHoleOp_2 CL3_Model_Env_LfpHoleOp_3
  CL3_Model_Env_LfpHoleOp_4 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockTyG_holeVal  Model_Inductives_BlockHoleFold.lean:55 *)
Theorem CL_Model_blockTyG_holeVal:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(d:'V CL_Model_BlockData) (psi:CL_Name -> num) (rhop:num -> 'V) (c:num).
       c < d.k ==>
       LENGTH (d.ppsM c psi) = d.nP + LENGTH (CL_Model_BlockData_IdsM d c psi) ==>
       CL_Semantics_Sat L (REVERSE ((CL_Model_BlockData_toLfp d).pars c psi)) rhop ==>
       CL_Semantics_BlockIdxOk L d.k (\(c1:num). d.uM c1 psi) rhop
         (\(c1:num). CL_Model_BlockData_IdsM d c1 psi) ==>
       CL_Semantics_BlockChainsOkG L d.k (CL_Model_BlockData_w d psi) rhop (\(c1:num). d.uM c1 psi)
         (\(c1:num). CL_Model_BlockData_IdsM d c1 psi)
         (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi) ==>
       FOLDL (CL_SetTheory_app L)
         (CL_Semantics_interp L (CL_Semantics_shiftE d.nP 0 rhop)
            (CL_Semantics_blockTyG d.k (CL_Model_BlockData_w d psi) (\(c1:num). d.uM c1 psi)
               (\(c1:num). CL_Model_BlockData_IdsM d c1 psi)
               (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi)
               (d.ppsM c psi)
               c))
         (CL_Semantics_frameIdx d.nP rhop) =
         CL_Model_LfpDatum_holeVal L (CL_Model_BlockData_toLfp d) psi rhop
           (CL_Semantics_blockFamG L d.k (CL_Model_BlockData_w d psi) rhop (\(c1:num). d.uM c1 psi)
              (\(c1:num). CL_Model_BlockData_IdsM d c1 psi)
              (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi))
           c)
Proof
  rpt strip_tac >>
  qabbrev_tac `P = (CL_Model_BlockData_toLfp d).pars c psi` >>
  qabbrev_tac `Idss = \c1. CL_Model_BlockData_IdsM d c1 psi` >>
  qabbrev_tac `Chs = CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi` >>
  qabbrev_tac `uf = \c1. d.uM c1 psi` >>
  `LENGTH P = d.nP` by
    (qunabbrev_tac `P` >> simp [CL_Model_BlockData_toLfp_def] >>
     irule LENGTH_TAKE >> decide_tac) >>
  `d.ppsM c psi = P ++ Idss c` by
    (qunabbrev_tac `P` >> qunabbrev_tac `Idss` >>
     simp [CL_Model_BlockData_toLfp_def, CL_Model_BlockData_IdsM_def, TAKE_DROP]) >>
  `CL_Semantics_SpineFit L (CL_Semantics_shiftE d.nP 0 rhop) P
     (CL_Semantics_frameIdx d.nP rhop)` by
    (drule_then (qspecl_then [`P`,`rhop`] mp_tac) CL_Model_spineFit_frameIdx_of_sat >>
     simp []) >>
  simp [CL_Semantics_blockTyG_def, CL_Model_interp_mkLamsAV_holeFam] >>
  qpat_x_assum `d.ppsM c psi = P ++ Idss c` (fn th => ONCE_REWRITE_TAC [th]) >>
  simp [CL_Model_holeFam_foldl_prefix, CL_Semantics_consList_frameIdx] >>
  `!X. CL_Model_LfpDatum_holeVal L (CL_Model_BlockData_toLfp d) psi rhop X c =
       CL_Model_holeFam L rhop (Idss c) (\vs. CL_SetTheory_app L (X c)
         (CL_Semantics_tupW L (uf c) vs))` by
    (qunabbrev_tac `Idss` >> qunabbrev_tac `uf` >>
     simp [CL_Model_LfpDatum_holeVal_def, CL_Model_BlockData_toLfp_def]) >>
  simp [] >>
  irule CL_Model_holeFam_congr >> simp [] >>
  gen_tac >> disch_tac >>
  `LENGTH vs = LENGTH (Idss c)` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  `CL_Semantics_shiftE (LENGTH (Idss c)) 0 (CL_Semantics_consList vs rhop) = rhop` by
    (qpat_x_assum `LENGTH vs = LENGTH (Idss c)` (fn th =>
       simp [GSYM th, CL_Semantics_shiftE_consList])) >>
  `CL_Semantics_frameIdx (LENGTH (Idss c)) (CL_Semantics_consList vs rhop) = vs` by
    (qpat_x_assum `LENGTH vs = LENGTH (Idss c)` (fn th =>
       simp [GSYM th, CL_Semantics_frameIdx_consList'])) >>
  `CL_Semantics_BlockBaseG L d.k (CL_Model_BlockData_w d psi)
      (CL_Semantics_consList vs rhop) uf Idss Chs c` by
    simp [CL_Semantics_BlockBaseG_def] >>
  drule_then (qspecl_then [`d.k`,`CL_Model_BlockData_w d psi`,`uf`,`Idss`,`Chs`,
    `CL_Semantics_consList vs rhop`,`c`] mp_tac) CL_Semantics_blockLeafBodyG_facts >>
  simp [CL_Semantics_consList_append, CL_Semantics_consList_frameIdx]
QED

(* Lean: ConLeche.Model.blockLeaf_frame  Model_Inductives_BlockHoleFold.lean:99 *)
Theorem CL_Model_blockLeaf_frame:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(d:'V CL_Model_BlockData) (psi:CL_Name -> num) (rhop:num -> 'V) (A:num -> (CL_Name -> num) -> CL_Term_Term).
       (!(c:num).
          c < d.k ==>
          A c psi =
            CL_Semantics_blockTyG d.k (CL_Model_BlockData_w d psi) (\(c1:num). d.uM c1 psi)
              (\(c1:num). CL_Model_BlockData_IdsM d c1 psi)
              (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi)
              (d.ppsM c psi)
              c) ==>
       (!(c:num). c < d.k ==> LENGTH (d.ppsM c psi) = d.nP + LENGTH (CL_Model_BlockData_IdsM d c psi)) ==>
       (!(c:num). c < d.k ==> CL_Semantics_Sat L (REVERSE ((CL_Model_BlockData_toLfp d).pars c psi)) rhop) ==>
       CL_Semantics_BlockIdxOk L d.k (\(c:num). d.uM c psi) rhop (\(c:num). CL_Model_BlockData_IdsM d c psi) ==>
       CL_Semantics_BlockChainsOkG L d.k (CL_Model_BlockData_w d psi) rhop (\(c:num). d.uM c psi)
         (\(c:num). CL_Model_BlockData_IdsM d c psi)
         (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi) ==>
       CL_Semantics_consList
         (MAP
            (\(c:num).
               FOLDL (CL_SetTheory_app L)
                 (CL_Semantics_interp L (CL_Semantics_shiftE d.nP 0 rhop) (A c psi))
                 (CL_Semantics_frameIdx d.nP rhop))
            (COUNT_LIST d.k))
         rhop =
         CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop
           (CL_Semantics_blockFamG L d.k (CL_Model_BlockData_w d psi) rhop (\(c:num). d.uM c psi)
              (\(c:num). CL_Model_BlockData_IdsM d c psi)
              (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi)))
Proof
  rpt strip_tac >>
  `(CL_Model_BlockData_toLfp d).k = d.k` by simp [CL_Model_BlockData_toLfp_def] >>
  simp [CL_Model_LfpDatum_frame_def] >>
  AP_THM_TAC >> AP_TERM_TAC >>
  simp [MAP_EQ_f, MEM_COUNT_LIST] >>
  rw [] >>
  irule CL_Model_blockTyG_holeVal >> simp []
QED
