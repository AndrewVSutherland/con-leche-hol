Theory CL3_Model_Env_LfpHoleOp_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CLT_Term_Syntax CLT_SetTheory_Derive_Pt CLT_Kernel_Name CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core CLT_SetModel_Value CLT_SetTheory_Derive_Univ
  CLT_Semantics_WellDenoted CLT_SetTheory_Derive_LfpFam CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_BlockTower_1
  CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_4
  CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6 CL3_Semantics_Tower_BlockTower_7
  CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9 CL3_Semantics_Tower_BlockTower_10
  CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12 CL3_Semantics_Tower_BlockTower_13
  CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15 CL3_Semantics_Tower_BlockTower_16
  CL3_Semantics_Tower_BlockTower_17 CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TaggedSum_1
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_Model_Env_LfpHoleOp_1
  CL3_Model_Env_LfpHoleOp_2 CL3_Model_Env_LfpHoleOp_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem hole_getD_range[local]:
  !f n j d. j < n ==> CL_List_getD (MAP f (COUNT_LIST n)) j d = f j
Proof
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_MAP, EL_COUNT_LIST, LENGTH_COUNT_LIST]
QED

Theorem hole_getD_exists[local]:
  !es i d P. i < LENGTH es ==>
    (P (CL_List_getD es i d) <=> ?e. oEL i es = SOME e /\ P e)
Proof
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM]
QED

(* Lean: ConLeche.Model.LfpDatum.holeOp_fibre  Model_Env_LfpHoleOp.lean:168 *)
Theorem CL_Model_LfpDatum_holeOp_fibre:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V).
       CL_Model_LfpDatum_HoleTmOk L D psi rhop ==>
       D.k <= D.N ==>
       (!(X:num -> 'V) (c:num).
          (!(j:num). j < D.nctors c ==> LENGTH (D.resIdx psi c j) = LENGTH (D.ids c psi)) ==>
          (!(t:'V).
             L.Mem t (CL_Model_LfpDatum_idx L D psi rhop c) ==>
             (!(x:'V).
                L.Mem x (CL_SetTheory_app L (CL_Model_LfpDatum_holeOp L D psi rhop X c) t) <=>
                  (?(j:num) (fs:'V list).
                     CL_Model_LfpDatum_HFits L D psi rhop X t c j fs /\
                     x =
                       (if D.w psi = 0 then
                          CL_SetTheory_pt L
                        else
                          CL_SetTheory_Tower_inj L j
                            (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L]))))))))
Proof
  rpt strip_tac
  >> fs [CL_Model_LfpDatum_idx_def, CL_Model_LfpDatum_HoleTmOk_def]
  >> ‘CL_Model_LfpDatum_holeTmFrame L D psi rhop t
         (CL_Semantics_ndMkTowerSet L X 0 D.N) = CL_Model_LfpDatum_frame L D psi rhop X’ by
       (irule (MP (SPEC_ALL CL_Model_LfpDatum_holeTmFrame_frame) (ASSUME “CL_SetTheory (L:'V CL_SetTheory_ops)”))
        >> simp [CL_Semantics_projS_ndMkTowerSet_zero] >> metis_tac [LESS_LESS_EQ_TRANS])
  >> fs [CL_Model_LfpDatum_holeTmFrame_def]
  >> simp [CL_Model_LfpDatum_holeOp_def, CL_Semantics_app_blockPhi,
           CL_Model_LfpDatum_holeChains_def, CL_Semantics_blockStepG_holeChs_mem_iff,
           LENGTH_COUNT_LIST, CL_Model_LfpDatum_HFits_def]
  >> AP_TERM_TAC >> ABS_TAC >> AP_TERM_TAC >> ABS_TAC
  >> Cases_on ‘j < D.nctors c’
  >> simp [hole_getD_range]
  >> ‘LENGTH (D.resIdx psi c j) = LENGTH (D.ids c psi)’ by metis_tac []
  >> ‘(!l. l < LENGTH (D.ids c psi) ==>
            CL_Semantics_interp L (CL_Semantics_consList fs (CL_Model_LfpDatum_frame L D psi rhop X))
              (CL_List_getD (D.resIdx psi c j) l CL_Term_instInhabitedTerm) = CL_SetTheory_Tower_projS L l t) <=>
       (!l. l < LENGTH (D.ids c psi) ==>
            ?e. oEL l (D.resIdx psi c j) = SOME e /\
                CL_Semantics_interp L (CL_Semantics_consList fs (CL_Model_LfpDatum_frame L D psi rhop X)) e =
                  CL_SetTheory_Tower_projS L l t)’ by
       (qsuff_tac ‘!l. l < LENGTH (D.ids c psi) ==>
           ((CL_Semantics_interp L (CL_Semantics_consList fs (CL_Model_LfpDatum_frame L D psi rhop X))
               (CL_List_getD (D.resIdx psi c j) l CL_Term_instInhabitedTerm) = CL_SetTheory_Tower_projS L l t) <=>
            ?e. oEL l (D.resIdx psi c j) = SOME e /\
                CL_Semantics_interp L (CL_Semantics_consList fs (CL_Model_LfpDatum_frame L D psi rhop X)) e =
                  CL_SetTheory_Tower_projS L l t)’
        >- metis_tac []
        >> rpt strip_tac
        >> qspecl_then [‘D.resIdx psi c j’, ‘l’, ‘CL_Term_instInhabitedTerm’,
             ‘\e. CL_Semantics_interp L (CL_Semantics_consList fs (CL_Model_LfpDatum_frame L D psi rhop X)) e =
                   CL_SetTheory_Tower_projS L l t’] mp_tac hole_getD_exists
        >> simp [])
  >> fs [CONJ_ASSOC]
QED

(* Lean: ConLeche.Model.LfpDatum.holeChains_ok  Model_Env_LfpHoleOp.lean:214 *)
Theorem CL_Model_LfpDatum_holeChains_ok:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V).
       CL_Model_LfpDatum_HoleTmOk L D psi rhop ==>
       D.k <= D.N ==>
       CL_Semantics_BlockIdxOk L D.N (\(c:num). D.u c psi) rhop (\(c:num). D.ids c psi) ==>
       (!(c:num).
          c < D.N ==> (!(j:num). j < D.nctors c ==> LENGTH (D.resIdx psi c j) = LENGTH (D.ids c psi))) ==>
       (!(X:num -> 'V).
          CL_SetTheory_InTupleSpaceU L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X ==>
          (!(c:num).
             c < D.N ==>
             (!(j:num).
                j < D.nctors c ==>
                CL_Semantics_FieldsOkB L (D.w psi) (CL_Model_LfpDatum_frame L D psi rhop X)
                  (D.fields psi c j) /\
                (!(fs:'V list).
                   CL_Semantics_SpineFit L (CL_Model_LfpDatum_frame L D psi rhop X) (D.fields psi c j) fs ==>
                   (!(e:CL_Term_Term).
                      MEM e (D.resIdx psi c j) ==>
                      CL_Semantics_WellDenoted L
                        (CL_Semantics_consList fs (CL_Model_LfpDatum_frame L D psi rhop X))
                        e))))) ==>
       CL_Semantics_BlockChainsOkG L D.N (D.w psi) rhop (\(c:num). D.u c psi) (\(c:num). D.ids c psi)
         (CL_Model_LfpDatum_holeChains D psi))
Proof
  rw [CL_Semantics_BlockChainsOkG_def, CL_Semantics_SumFieldsOkB_def]
  >> ‘CL_SetTheory_InTupleSpaceU L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop)
         (\c. CL_SetTheory_Tower_projS L c Y)’ by
       (rw [CL_SetTheory_InTupleSpaceU_def, CL_Model_LfpDatum_idx_def,
            GSYM CL_SetModel_lfpFamSpace_eq]
        >> drule_then (qspecl_then [‘D.N’, ‘D.w psi’, ‘rhop’, ‘\c. D.u c psi’, ‘\c. D.ids c psi’] mp_tac)
                      CL_Semantics_projS_mem_famsSpaceB >> simp [])
  >> ‘CL_Model_LfpDatum_holeTmFrame L D psi rhop t Y =
         CL_Model_LfpDatum_frame L D psi rhop (\c. CL_SetTheory_Tower_projS L c Y)’ by
       (fs [CL_Model_LfpDatum_HoleTmOk_def]
        >> drule_then (qspecl_then [‘D’,‘psi’,‘rhop’,‘\c. CL_SetTheory_Tower_projS L c Y’,‘t’,‘Y’] irule)
             CL_Model_LfpDatum_holeTmFrame_frame >> simp [])
  >> ‘!i. i < D.k ==> CL_Semantics_WellDenoted L
          (CL_Semantics_cons t (CL_Semantics_cons Y rhop)) (CL_Model_LfpDatum_holeTm D psi i)’ by
       (rw [CL_Model_LfpDatum_holeTm_def]
        >> drule_then (qspecl_then [‘D.N’, ‘D.w psi’, ‘rhop’, ‘\c. D.u c psi’, ‘\c. D.ids c psi’] mp_tac)
                      CL_Semantics_holeTmAV_wellDenoted
        >> simp [] >> metis_tac [LESS_LESS_EQ_TRANS])
  >> qpat_x_assum ‘MEM Fs _’ mp_tac
  >> simp [CL_Model_LfpDatum_holeChains_def, CL_Semantics_holeChs_def, CL_Semantics_termChs_def,
           MEM_MAP, LENGTH_COUNT_LIST, MEM_COUNT_LIST, MAP_MAP_o, combinTheory.o_DEF, hole_getD_range]
  >> disch_then (qx_choose_then ‘j’ strip_assume_tac) >> gvs [hole_getD_range]
  >> qpat_x_assum ‘!X. CL_SetTheory_InTupleSpaceU _ _ _ _ X ==> _’
       (qspecl_then [‘\c. CL_SetTheory_Tower_projS L c Y’] mp_tac)
  >> simp [] >> disch_then (qspec_then ‘c’ mp_tac) >> simp []
  >> disch_then (qspec_then ‘j’ mp_tac) >> simp [] >> strip_tac
  >> drule_then irule CL_Semantics_FieldsOkB_append_idxEq
  >> reverse conj_tac
  >- (drule_then (qspecl_then [‘D.w psi’,‘D.k’,‘CL_Model_LfpDatum_holeTm D psi’,
                               ‘CL_Semantics_cons t (CL_Semantics_cons Y rhop)’] mp_tac)
                 CL_Semantics_FieldsOkB_holeEntsAV
      >> simp [] >> disch_then (qspecl_then [‘D.fields psi c j’, ‘[]’] mp_tac)
      >> simp [CL_Semantics_consList_def, GSYM CL_Model_LfpDatum_holeTmFrame_def])
  >> rpt strip_tac
  >> ‘CL_Semantics_SpineFit L
        (CL_Model_LfpDatum_frame L D psi rhop (\c. CL_SetTheory_Tower_projS L c Y))
        (D.fields psi c j) bs’ by
       (drule_then (qspecl_then [‘D.k’,‘CL_Model_LfpDatum_holeTm D psi’, ‘D.fields psi c j’,‘[]’,
                                 ‘CL_Semantics_cons t (CL_Semantics_cons Y rhop)’,‘bs’] mp_tac)
                   CL_Semantics_spineFit_holeEntsAV
        >> simp [CL_Semantics_consList_def, GSYM CL_Model_LfpDatum_holeTmFrame_def])
  >> drule_then (qspecl_then [‘D.u c psi’,‘D.k’,‘CL_Model_LfpDatum_holeTm D psi’,‘rhop’,‘D.ids c psi’] mp_tac)
                CL_Semantics_holeEqsAV_ok
  >> fs [CL_Semantics_BlockIdxOk_def]
  >> disch_then (qspecl_then [‘Y’,‘t’] mp_tac) >> simp []
  >> disch_then (qspecl_then [‘bs’,‘D.resIdx psi c j’] mp_tac)
  >> ‘LENGTH bs = LENGTH (D.fields psi c j)’ by metis_tac [CL_Semantics_SpineFit_length_eq]
  >> simp [GSYM CL_Model_LfpDatum_holeTmFrame_def]
QED
