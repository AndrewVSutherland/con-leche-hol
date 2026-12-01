Theory CL3_Model_Inductives_ContN2_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit CLT_SetTheory_Derive_Sigma CLT_SetTheory_Core
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TupleTower_1
  CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5
  CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem idxSet_clauses:
  CL_Semantics_idxSet L u rho [] = CL_SetTheory_unitSetAt L u /\
  CL_Semantics_idxSet L u rho (FF :: Fs) =
    CL_SetTheory_sigmaSet L u (CL_Semantics_interp L rho FF)
      (\x. CL_Semantics_idxSet L u (CL_Semantics_cons x rho) Fs)
Proof
  simp [CL_Semantics_idxSet_def, CL_Semantics_teleOfFields_def,
        CL_SetTheory_Tower_towerSet_def]
QED

(* Lean: ConLeche.Model.idxSet_of_mkPisAV_eq  Model_Inductives_ContN2.lean:260 *)
Theorem CL_Model_idxSet_of_mkPisAV_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (Fs:CL_Term_Term list) (Fs':CL_Term_Term list) (rho:num -> 'V) (rho':num -> 'V) (n:num) (n':num).
       LENGTH Fs = LENGTH Fs' ==>
       CL_Semantics_interp L rho (CL_Semantics_mkPisAV Fs (CL_Term_Term_sort n)) =
         CL_Semantics_interp L rho' (CL_Semantics_mkPisAV Fs' (CL_Term_Term_sort n')) ==>
       CL_Semantics_idxSet L u rho Fs = CL_Semantics_idxSet L u rho' Fs')
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> Induct_on `Fs`
  >- (Cases_on `Fs'` >> simp [idxSet_clauses])
  >> gen_tac >> Cases_on `Fs'` >> simp [] >> rpt strip_tac
  >> rename1 `CL_Semantics_idxSet L u rho (FF :: Fs) =
               CL_Semantics_idxSet L u rho' (FF' :: Fs')`
  >> rename1 `CL_Semantics_interp L rho (CL_Semantics_mkPisAV (FF :: Fs) (CL_Term_Term_sort n)) =
               CL_Semantics_interp L rho' (CL_Semantics_mkPisAV (FF' :: Fs') (CL_Term_Term_sort n'))`
  >> Cases_on `?vs. CL_Semantics_SpineFit L rho (FF :: Fs) vs`
  >- (pop_assum strip_assume_tac
      >> mp_tac (Q.SPECL [`FF`, `FF'`, `Fs`, `Fs'`, `rho`, `rho'`, `n`, `n'`]
            (UNDISCH (Q.SPEC `L` CL_Semantics_mkPisAV_cons_eq)))
      >> simp [] >> disch_then (qspec_then `vs` mp_tac) >> simp []
      >> strip_tac
      >> simp [idxSet_clauses]
      >> qpat_x_assum `CL_Semantics_interp L rho FF = _` (SUBST1_TAC o SYM)
      >> irule (UNDISCH (Q.SPEC `L` CL_Model_sigmaSet_congr))
      >> rpt strip_tac >> BETA_TAC
      >> rename1 `CL_Semantics_idxSet L u (CL_Semantics_cons x rho) Fs = _`
      >> qpat_x_assum `!xs r r' k k'. _` (qspecl_then [`Fs'`, `CL_Semantics_cons x rho`,
             `CL_Semantics_cons x rho'`, `n`, `n'`] mp_tac)
      >> simp [])
  >> `!vs. ~CL_Semantics_SpineFit L rho' (FF' :: Fs') vs` by
      (mp_tac (Q.SPECL [`FF :: Fs`, `FF' :: Fs'`, `rho`, `rho'`, `n`, `n'`]
         (UNDISCH (Q.SPEC `L` CL_Semantics_spineFit_iff_of_mkPisAV_eq)))
       >> simp [] >> metis_tac [])
  >> `!vs. ~CL_Semantics_SpineFit L rho (FF :: Fs) vs` by metis_tac []
  >> `!z. ~L.Mem z (CL_Semantics_idxSet L u rho (FF :: Fs))` by
       metis_tac [CL_Model_not_mem_idxSet_of_noFit]
  >> `!z. ~L.Mem z (CL_Semantics_idxSet L u rho' (FF' :: Fs'))` by
       metis_tac [CL_Model_not_mem_idxSet_of_noFit]
  >> qpat_x_assum `CL_SetTheory L` (strip_assume_tac o REWRITE_RULE [CL_SetTheory_def])
  >> first_x_assum (fn th => MATCH_MP_TAC th) >> simp []
QED
