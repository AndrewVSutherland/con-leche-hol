Theory CL3_Model_Inductives_BlockHoleFold_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT_SetModel_TupleTower CL_Semantics_Interp_1 CLT_Term_Syntax CLT_Kernel_Name CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CLT_Term_Subst CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3
  CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6
  CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9
  CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12
  CL3_Semantics_Tower_BlockTower_13 CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15
  CL3_Semantics_Tower_BlockTower_16 CL3_Semantics_Tower_BlockTower_17 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Inductives_BlockLfpHoles_1 CL3_Model_Inductives_BlockLfpHoles_2 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_DeclaredShapes_1 CL3_Model_Inductives_DeclaredShapes_2
  CL3_Model_Inductives_DeclaredShapes_3 CL3_Model_Inductives_DeclaredShapes_4
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Env_LfpHoleOp_1 CL3_Model_Env_LfpHoleOp_2
  CL3_Model_Env_LfpHoleOp_3 CL3_Model_Env_LfpHoleOp_4 CL3_Model_Inductives_BlockHoleFold_1
  CL3_Model_Inductives_BlockHoleFold_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockHFits_lfp_iff  Model_Inductives_BlockHoleFold.lean:176 *)
Theorem CL_Model_blockHFits_lfp_iff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mo:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env mo ==>
       (!(d:'V CL_Model_BlockData) (lps:CL_Name list).
          CL_Model_BlockHoleFacts L env mo d lps ==>
          d.nInst = 0 ==>
          (!(A:num -> (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num).
             (!(c:num).
                c < d.k ==>
                A c psi =
                  CL_Semantics_blockTyG d.k (CL_Model_BlockData_w d psi) (\(c1:num). d.uM c1 psi)
                    (\(c1:num). CL_Model_BlockData_IdsM d c1 psi)
                    (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi)
                    (d.ppsM c psi)
                    c) ==>
             (!(rhop:num -> 'V).
                CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
                (!(c:num).
                   c < d.k ==> LENGTH (d.ppsM c psi) = d.nP + LENGTH (CL_Model_BlockData_IdsM d c psi)) ==>
                CL_Semantics_BlockIdxOk L d.k (\(c:num). d.uM c psi) rhop
                  (\(c:num). CL_Model_BlockData_IdsM d c psi) ==>
                CL_Semantics_BlockChainsOkG L d.k (CL_Model_BlockData_w d psi) rhop (\(c:num). d.uM c psi)
                  (\(c:num). CL_Model_BlockData_IdsM d c psi)
                  (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi) ==>
                (!(m:num).
                   m < d.k ==>
                   (!(j:num).
                      j < LENGTH (d.ctorsM m) ==>
                      (!(i:num).
                         i < LENGTH (CL_List_getD (CL_Model_BlockData_Fss d m psi) j []) ==>
                         (!(ass:'V list).
                            LENGTH ass = i ==>
                            CL_Semantics_SpineFit L rhop
                              (TAKE i (CL_List_getD (CL_Model_BlockData_Fss d m psi) j []))
                              ass ==>
                            CL_Semantics_interp L
                              (CL_Semantics_consList ass
                                 (CL_Semantics_consList
                                    (MAP
                                       (\(c:num).
                                          FOLDL (CL_SetTheory_app L)
                                            (CL_Semantics_interp L (CL_Semantics_shiftE d.nP 0 rhop)
                                               (A c psi))
                                            (CL_Semantics_frameIdx d.nP rhop))
                                       (COUNT_LIST d.k))
                                    rhop))
                              (CL_List_getD (CL_Model_BlockData_absF d psi m j) i CL_Term_instInhabitedTerm) =
                              CL_Semantics_interp L (CL_Semantics_consList ass rhop)
                                (CL_List_getD (CL_List_getD (CL_Model_BlockData_Fss d m psi) j []) i
                                   CL_Term_instInhabitedTerm)))) ==>
                   (!(t:'V) (j:num) (fs:'V list).
                      CL_Model_LfpDatum_HFits L (CL_Model_BlockData_toLfp d) psi rhop
                        (CL_Semantics_blockFamG L d.k (CL_Model_BlockData_w d psi) rhop
                           (\(c:num). d.uM c psi)
                           (\(c:num). CL_Model_BlockData_IdsM d c psi)
                           (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi))
                        t
                        m
                        j
                        fs <=>
                        CL_Model_BlockData_DeclaredFit L d psi rhop t m j fs))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `m < CL_Model_BlockData_N d` by fs [CL_Model_BlockData_N_def] >>
  `!c. c < d.k ==> CL_Semantics_Sat L
        (REVERSE ((CL_Model_BlockData_toLfp d).pars c psi)) rhop` by
    (qpat_x_assum `CL_Model_BlockHoleFacts _ _ _ _ _`
       (mp_tac o (fn th => List.nth (CONJUNCTS th, 4)) o
        REWRITE_RULE [CL_Model_BlockHoleFacts_def]) >>
     rpt strip_tac >> first_x_assum irule >> simp []) >>
  `CL_Semantics_consList
     (MAP (\c. FOLDL (CL_SetTheory_app L)
            (CL_Semantics_interp L (CL_Semantics_shiftE d.nP 0 rhop) (A c psi))
            (CL_Semantics_frameIdx d.nP rhop)) (COUNT_LIST d.k)) rhop =
   CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop
     (CL_Semantics_blockFamG L d.k (CL_Model_BlockData_w d psi) rhop
        (\c. d.uM c psi) (\c. CL_Model_BlockData_IdsM d c psi)
        (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi))` by
    (drule CL_Model_blockLeaf_frame >>
     disch_then (qspecl_then [`d`,`psi`,`rhop`,`A`] mp_tac) >> simp []) >>
  qpat_x_assum `CL_Semantics_consList _ _ = CL_Model_LfpDatum_frame _ _ _ _ _`
    (fn th => simp [CL_Model_LfpDatum_HFits_def, GSYM th]) >>
  simp [CL_Model_BlockData_DeclaredFit_def, CL_Model_BlockData_toLfp_def] >>
  Cases_on `j < LENGTH (d.ctorsM m)` >> simp [] >>
  qpat_x_assum `!j. j < LENGTH (d.ctorsM m) ==> _`
    (qspec_then `j` (fn th =>
       qpat_assum `j < LENGTH (d.ctorsM m)` (assume_tac o MP th))) >>
  qabbrev_tac `Hs = MAP (\c. FOLDL (CL_SetTheory_app L)
            (CL_Semantics_interp L (CL_Semantics_shiftE d.nP 0 rhop) (A c psi))
            (CL_Semantics_frameIdx d.nP rhop)) (COUNT_LIST d.k)` >>
  qabbrev_tac `Fs = CL_List_getD (CL_Model_BlockData_Fss d m psi) j []` >>
  qabbrev_tac `Es = CL_List_getD (CL_Model_BlockData_Ess d m psi) j []` >>
  `LENGTH Hs = d.k` by simp [Abbr`Hs`, LENGTH_COUNT_LIST] >>
  `LENGTH Es = LENGTH (CL_Model_BlockData_IdsM d m psi)` by
    (simp [Abbr`Es`] >>
     qpat_x_assum `CL_Model_BlockHoleFacts _ _ _ _ _`
       (mp_tac o (fn th => List.nth (CONJUNCTS th, 6)) o
        REWRITE_RULE [CL_Model_BlockHoleFacts_def]) >> metis_tac []) >>
  `LENGTH (CL_Model_BlockData_absF d psi m j) = LENGTH Fs` by
    (simp [Abbr`Fs`] >>
     qpat_x_assum `CL_Model_BlockHoleFacts _ _ _ _ _`
       (mp_tac o (fn th => List.nth (CONJUNCTS th, 1)) o
        REWRITE_RULE [CL_Model_BlockHoleFacts_def]) >>
     disch_then (qspecl_then [`psi`, `m`] mp_tac) >> simp [] >>
     disch_then (qspec_then `j` mp_tac) >> simp [CL_Model_DeclaredFieldShapes_def]) >>
  `CL_Semantics_SpineFit L (CL_Semantics_consList Hs rhop)
        (CL_Model_BlockData_absF d psi m j) fs <=>
   CL_Semantics_SpineFit L rhop Fs fs` by
    (drule CL_Semantics_spineFit_congr_fit >>
     disch_then (qspecl_then [`CL_Semantics_consList Hs rhop`, `rhop`,
       `CL_Model_BlockData_absF d psi m j`, `Fs`] mp_tac) >>
     simp []) >>
  `!l. l < LENGTH Es ==> oEL l (CL_Model_BlockData_absE d psi m j) =
       SOME (CL_Term_Term_liftN d.k (CL_List_getD Es l CL_Term_instInhabitedTerm) (LENGTH Fs))` by
    (qpat_x_assum `Abbrev (Es = _)` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     qpat_x_assum `Abbrev (Fs = _)` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     asm_simp_tac std_ss [CL_Model_BlockData_absE_def] >>
     simp [oEL_THM, EL_MAP, CL_List_getD_def, CL_Option_getD_def]) >>
  Cases_on `CL_Semantics_SpineFit L rhop Fs fs` >> simp [] >>
  `LENGTH fs = LENGTH Fs` by
    (drule CL_Semantics_SpineFit_length_eq >>
     disch_then (qspecl_then [`Fs`, `rhop`, `fs`] mp_tac) >> simp []) >>
  `!e. CL_Semantics_interp L (CL_Semantics_consList fs (CL_Semantics_consList Hs rhop))
       (CL_Term_Term_liftN d.k e (LENGTH Fs)) =
     CL_Semantics_interp L (CL_Semantics_consList fs rhop) e` by
    (gen_tac >> drule CL_Model_interp_liftN_consList2 >>
     disch_then (qspecl_then [`e`, `fs`, `Hs`, `rhop`] mp_tac) >> simp []) >>
  `!l. l < LENGTH (CL_Model_BlockData_IdsM d m psi) ==>
       oEL l (CL_Model_BlockData_absE d psi m j) =
       SOME (CL_Term_Term_liftN d.k (CL_List_getD Es l CL_Term_instInhabitedTerm) (LENGTH Fs))` by
    (qpat_assum `LENGTH Es = _` (fn th => ONCE_REWRITE_TAC [GSYM th]) >> simp []) >>
  simp []
QED
