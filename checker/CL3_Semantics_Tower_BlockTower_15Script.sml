Theory CL3_Semantics_Tower_BlockTower_15
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Verify_Denote CLT_Semantics_Interp CLT_Semantics_WellDenoted CL_Semantics_Interp_1
  CL_Semantics_WellDenoted_1 CLT_SetTheory_Core CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2 CL3_SetModel_TupleTower_1
  CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5
  CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9
  CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3
  CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6
  CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9
  CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12
  CL3_Semantics_Tower_BlockTower_13 CL3_Semantics_Tower_BlockTower_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.holeEqsAV_ok  Semantics_Tower_BlockTower.lean:1280 *)
Theorem CL_Semantics_holeEqsAV_ok:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (k:num) (H:num -> CL_Term_Term) (rhop:num -> 'V) (Ids:CL_Term_Term list).
       CL_Semantics_IdxOk L u rhop Ids ==>
       (!(Y:'V) (t:'V).
          L.Mem t (CL_Semantics_idxSet L u rhop Ids) ==>
          (!(m:num).
             m < k ==> CL_Semantics_WellDenoted L (CL_Semantics_cons t (CL_Semantics_cons Y rhop)) (H m)) ==>
          (!(bs:'V list) (nF:num).
             LENGTH bs = nF ==>
             (!(Es:CL_Term_Term list).
                (!(E:CL_Term_Term).
                   MEM E Es ==>
                   CL_Semantics_WellDenoted L
                     (CL_Semantics_consList bs
                        (CL_Semantics_substE L (CL_Semantics_holeTau k H) 0
                           (CL_Semantics_cons t (CL_Semantics_cons Y rhop))))
                     E) ==>
                LENGTH Es = LENGTH Ids ==>
                CL_Semantics_EqsOk L
                  (CL_Semantics_consList bs (CL_Semantics_cons t (CL_Semantics_cons Y rhop)))
                  (CL_Semantics_holeEqsAV k H (LENGTH Ids) nF Es)))))
Proof
  rpt strip_tac >>
  qpat_x_assum ‘LENGTH bs = nF’ (SUBST_ALL_TAC o SYM) >>
  rw [CL_Semantics_EqsOk_def, CL_Semantics_holeEqsAV_def,
      MEM_MAP, MEM_COUNT_LIST] >>
  gvs []
  >- (‘CL_Semantics_substE L (CL_Semantics_holeTau k H) (LENGTH bs)
         (CL_Semantics_consList bs (CL_Semantics_cons t (CL_Semantics_cons Y rhop))) =
       CL_Semantics_consList bs (CL_Semantics_substE L (CL_Semantics_holeTau k H) 0
         (CL_Semantics_cons t (CL_Semantics_cons Y rhop)))’ by
       (drule_then (qspecl_then [‘CL_Semantics_holeTau k H’, ‘bs’, ‘0’,
          ‘CL_Semantics_cons t (CL_Semantics_cons Y rhop)’] mp_tac)
          CL_Semantics_substE_consList >> simp []) >>
      simp [CL_Semantics_WellDenoted_substAV, CL_Semantics_holeTau_wellDenoted] >>
      first_x_assum irule >> irule CL_Semantics_getD_mem_of_lt >> gvs []) >>
  drule_then (match_mp_tac o Q.SPECL [‘u’, ‘i:num’, ‘Ids’, ‘rhop’])
    CL_Semantics_projNV_wellDenoted_tower >>
  gvs [CL_Semantics_WellDenoted_bvar, CL_Semantics_interp_bvar,
       CL_Semantics_Xframe_t, CL_Semantics_idxSet_def,
       CL_Semantics_IdxOk_def]
QED
