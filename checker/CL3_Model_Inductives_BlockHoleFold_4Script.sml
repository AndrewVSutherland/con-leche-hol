Theory CL3_Model_Inductives_BlockHoleFold_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CLT_Term_Syntax CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs
  CLT_Term_Subst CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Semantics_Tower_BlockTower_1
  CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_4
  CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6 CL3_Semantics_Tower_BlockTower_7
  CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9 CL3_Semantics_Tower_BlockTower_10
  CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12 CL3_Semantics_Tower_BlockTower_13
  CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15 CL3_Semantics_Tower_BlockTower_16
  CL3_Semantics_Tower_BlockTower_17 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_BlockLfpHoles_1 CL3_Model_Inductives_BlockLfpHoles_2
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_DeclaredShapes_1
  CL3_Model_Inductives_DeclaredShapes_2 CL3_Model_Inductives_DeclaredShapes_3
  CL3_Model_Inductives_DeclaredShapes_4 CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Env_LfpHoleOp_1
  CL3_Model_Env_LfpHoleOp_2 CL3_Model_Env_LfpHoleOp_3 CL3_Model_Env_LfpHoleOp_4
  CL3_Model_Inductives_BlockHoleFold_1 CL3_Model_Inductives_BlockHoleFold_2
  CL3_Model_Inductives_BlockHoleFold_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockResIdxFit_lfp  Model_Inductives_BlockHoleFold.lean:262 *)
Theorem CL_Model_blockResIdxFit_lfp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mo:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env mo ==>
       (!(d:'V CL_Model_BlockData) (lps:CL_Name list).
          CL_Model_BlockHoleFacts L env mo d lps ==>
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
                   m < CL_Model_BlockData_N d ==>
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
                   (!(j:num).
                      j < LENGTH (d.ctorsM m) ==>
                      (!(fs:'V list).
                         CL_Semantics_SpineFit L rhop (CL_List_getD (CL_Model_BlockData_Fss d m psi) j [])
                           fs ==>
                         CL_Semantics_SpineFit L rhop (CL_Model_BlockData_IdsM d m psi)
                           (MAP (CL_Semantics_interp L (CL_Semantics_consList fs rhop))
                              (CL_List_getD (CL_Model_BlockData_Ess d m psi) j [])))) ==>
                   (!(j:num).
                      j < (CL_Model_BlockData_toLfp d).nctors m ==>
                      (!(fs:'V list).
                         CL_Semantics_SpineFit L
                           (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop
                              (CL_Semantics_blockFamG L d.k (CL_Model_BlockData_w d psi) rhop
                                 (\(c:num). d.uM c psi)
                                 (\(c:num). CL_Model_BlockData_IdsM d c psi)
                                 (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi)))
                           ((CL_Model_BlockData_toLfp d).fields psi m j)
                           fs ==>
                         CL_Semantics_SpineFit L rhop ((CL_Model_BlockData_toLfp d).ids m psi)
                           (MAP
                              (CL_Semantics_interp L
                                 (CL_Semantics_consList fs
                                    (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop
                                       (CL_Semantics_blockFamG L d.k (CL_Model_BlockData_w d psi) rhop
                                          (\(c:num). d.uM c psi)
                                          (\(c:num). CL_Model_BlockData_IdsM d c psi)
                                          (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi)))))
                              ((CL_Model_BlockData_toLfp d).resIdx psi m j)))))))))
Proof
  rpt strip_tac
  >> ‘!c. c < d.k ==>
      CL_Semantics_Sat L (REVERSE ((CL_Model_BlockData_toLfp d).pars c psi)) rhop’
    by (gen_tac >> qpat_assum ‘CL_Model_BlockHoleFacts L env mo d lps’
          (fn th => mp_tac (List.nth (CONJUNCTS (REWRITE_RULE [CL_Model_BlockHoleFacts_def] th),4)))
        >> disch_then (qspecl_then [‘psi’, ‘c’] mp_tac)
        >> metis_tac [])
  >> qpat_assum ‘CL_SetTheory L’ (fn th =>
       qspecl_then [‘d’, ‘psi’, ‘rhop’, ‘A’] mp_tac
         (MATCH_MP CL_Model_blockLeaf_frame th))
  >> impl_tac >- first_assum ACCEPT_TAC
  >> impl_tac >- first_assum ACCEPT_TAC
  >> impl_tac >- first_assum ACCEPT_TAC
  >> impl_tac >- first_assum ACCEPT_TAC
  >> impl_tac >- first_assum ACCEPT_TAC
  >> disch_then (SUBST_ALL_TAC o SYM)
  >> qabbrev_tac ‘hs = MAP
       (\c. FOLDL (CL_SetTheory_app L)
         (CL_Semantics_interp L (CL_Semantics_shiftE d.nP 0 rhop) (A c psi))
         (CL_Semantics_frameIdx d.nP rhop)) (COUNT_LIST d.k)’
  >> ‘LENGTH hs = d.k’ by simp [Abbr ‘hs’, LENGTH_COUNT_LIST]
  >> fs [CL_Model_BlockData_toLfp_def]
  >> qabbrev_tac ‘FF = CL_Model_BlockData_absF d psi m j’
  >> qabbrev_tac ‘SS = CL_List_getD (CL_Model_BlockData_Fss d m psi) j []’
  >> ‘LENGTH FF = LENGTH SS’
    by (unabbrev_all_tac
        >> qpat_assum ‘CL_Model_BlockHoleFacts L env mo d lps’
             (qspecl_then [‘psi’, ‘m’] mp_tac o CONJUNCT1 o CONJUNCT2 o
              REWRITE_RULE [CL_Model_BlockHoleFacts_def])
        >> impl_tac >- first_assum ACCEPT_TAC
        >> disch_then (qspec_then ‘j’ mp_tac)
        >> simp [CL_Model_DeclaredFieldShapes_def])
  >> ‘CL_Semantics_SpineFit L rhop SS fs’
    by (qpat_assum ‘CL_SetTheory L’ (fn th =>
          qspecl_then [‘CL_Semantics_consList hs rhop’, ‘rhop’, ‘FF’, ‘SS’] mp_tac
            (MATCH_MP CL_Semantics_spineFit_congr_fit th))
        >> impl_tac >- first_assum ACCEPT_TAC
        >> impl_tac
        >- (rpt strip_tac
            >> ‘i < LENGTH SS’ by metis_tac []
            >> qunabbrev_tac ‘FF’ >> qunabbrev_tac ‘SS’
            >> qpat_x_assum ‘!j. j < LENGTH (d.ctorsM m) ==> !(i:num). _’
                 (qspec_then ‘j’ mp_tac)
            >> impl_tac >- first_assum ACCEPT_TAC
            >> disch_then (qspec_then ‘i’ mp_tac)
            >> impl_tac >- first_assum ACCEPT_TAC
            >> disch_then (qspec_then ‘ass’ mp_tac)
            >> asm_rewrite_tac [])
        >> disch_then (qspec_then ‘fs’ mp_tac) >> simp [])
  >> ‘LENGTH fs = LENGTH SS’ by metis_tac [CL_Semantics_SpineFit_length_eq]
  >> ‘MAP (CL_Semantics_interp L (CL_Semantics_consList fs
             (CL_Semantics_consList hs rhop))) (CL_Model_BlockData_absE d psi m j) =
      MAP (CL_Semantics_interp L (CL_Semantics_consList fs rhop))
        (CL_List_getD (CL_Model_BlockData_Ess d m psi) j [])’
    by (qunabbrev_tac ‘SS’
        >> simp [CL_Model_BlockData_absE_def, MAP_MAP_o, combinTheory.o_DEF, MAP_EQ_f]
        >> rpt strip_tac
        >> qpat_assum ‘CL_SetTheory L’ (fn th =>
             qspecl_then [‘x’, ‘fs’, ‘hs’, ‘rhop’] mp_tac
               (MATCH_MP CL_Model_interp_liftN_consList2 th))
        >> asm_rewrite_tac [])
  >> asm_rewrite_tac []
  >> qunabbrev_tac ‘SS’
  >> qpat_x_assum ‘!j. j < LENGTH (d.ctorsM m) ==>
          !fs. CL_Semantics_SpineFit _ _ _ fs ==> _’ (qspec_then ‘j’ mp_tac)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> disch_then (qspec_then ‘fs’ mp_tac) >> simp []
QED
