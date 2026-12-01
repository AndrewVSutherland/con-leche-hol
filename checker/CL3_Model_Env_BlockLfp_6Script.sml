Theory CL3_Model_Env_BlockLfp_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetModel_TupleTower
  CLT_Term_Syntax CLT_Semantics_Interp CL3_SetModel_Access_1 CL3_SetModel_Access_3 CL3_SetModel_Access_5
  CL3_SetModel_Access_7 CL3_SetModel_Access_9 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.LfpDatum.FitAcc  Model_Env_BlockLfp.lean:224 *)
Definition CL_Model_LfpDatum_FitAcc_def:
  (CL_Model_LfpDatum_FitAcc : 'V CL_SetTheory_ops -> 'V CL_Model_LfpDatum -> (CL_Name -> num) -> (num -> 'V) -> 'V -> bool)
    (L:'V CL_SetTheory_ops)
    (D:'V CL_Model_LfpDatum)
    (psi:CL_Name -> num)
    (rhop:num -> 'V)
    (A:'V) <=>
    !(X:num -> 'V).
      CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X ==>
      (!(c:num).
         c < D.N ==>
         (!(t:'V) (j:num) (fs:'V list).
            CL_Model_LfpDatum_HFits L D psi rhop X t c j fs ==>
            (?(B:'V) (g:'V -> num # ('V # 'V)).
               CL_SetTheory_Subset L B A /\
               (!(b:'V).
                  L.Mem b B ==> CL_SetTheory_InTup L D.N (CL_Model_LfpDatum_idx L D psi rhop) X (g b)) /\
               (!(X':num -> 'V).
                  CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X' ==>
                  (!(b:'V).
                     L.Mem b B ==> CL_SetTheory_InTup L D.N (CL_Model_LfpDatum_idx L D psi rhop) X' (g b)) ==>
                  CL_Model_LfpDatum_HFits L D psi rhop X' t c j fs))))
End

(* Lean: ConLeche.Model.LfpDatum.FitAcc.mono  Model_Env_BlockLfp.lean:237 *)
Theorem CL_Model_LfpDatum_FitAcc_mono:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V) (A:'V).
       CL_Model_LfpDatum_FitAcc L D psi rhop A ==>
       (!(X:num -> 'V) (Y:num -> 'V).
          CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X ==>
          CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) Y ==>
          CL_SetTheory_TupleLe L D.N (CL_Model_LfpDatum_idx L D psi rhop) X Y ==>
          (!(c:num).
             c < D.N ==>
             (!(t:'V) (j:num) (fs:'V list).
                CL_Model_LfpDatum_HFits L D psi rhop X t c j fs ==>
                CL_Model_LfpDatum_HFits L D psi rhop Y t c j fs))))
Proof
  rw [CL_Model_LfpDatum_FitAcc_def] >>
  qpat_x_assum `!Z. _` (qspecl_then [`X`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`c`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`t`, `j`, `fs`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  strip_tac >>
  first_x_assum (qspec_then `Y` irule) >>
  fs [CL_SetTheory_InTup_def, CL_SetTheory_TupleLe_def,
      CL_SetTheory_FamLe_def, CL_SetTheory_Subset_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.LfpDatum.FitAcc.accTuple  Model_Env_BlockLfp.lean:248 *)
Theorem CL_Model_LfpDatum_FitAcc_accTuple:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V) (A:'V).
       CL_Model_LfpDatum_FitAcc L D psi rhop A ==>
       (!(X:num -> 'V).
          CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X ==>
          (!(c:num).
             c < D.N ==>
             (!(t:'V).
                L.Mem t (CL_Model_LfpDatum_idx L D psi rhop c) ==>
                (!(x:'V).
                   L.Mem x (CL_SetTheory_app L (D.Phi psi rhop X c) t) <=>
                     (?(j:num) (fs:'V list).
                        CL_Model_LfpDatum_HFits L D psi rhop X t c j fs /\ x = D.inj psi c j fs))))) ==>
       CL_SetTheory_AccTuple L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) D.N
         (CL_Model_LfpDatum_idx L D psi rhop)
         (D.Phi psi rhop)
         A)
Proof
  rw [CL_Model_LfpDatum_FitAcc_def, CL_SetTheory_AccTuple_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.LfpDatum.FitAcc.congr  Model_Env_BlockLfp.lean:260 *)
Theorem CL_Model_LfpDatum_FitAcc_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (D':'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V) (A:'V).
       D.w psi = D'.w psi ==>
       D.N = D'.N ==>
       D.k = D'.k ==>
       (!(m:num). D.u m psi = D'.u m psi) ==>
       (!(c:num). D.ids c psi = D'.ids c psi) ==>
       (!(c:num). D.nctors c = D'.nctors c) ==>
       (!(c:num) (j:num). j < D.nctors c ==> D.fields psi c j = D'.fields psi c j) ==>
       (!(c:num) (j:num). j < D.nctors c ==> D.resIdx psi c j = D'.resIdx psi c j) ==>
       CL_Model_LfpDatum_FitAcc L D psi rhop A ==>
       CL_Model_LfpDatum_FitAcc L D' psi rhop A)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  `!X. CL_Model_LfpDatum_frame L D psi rhop X =
       CL_Model_LfpDatum_frame L D' psi rhop X` by
    (Q.X_GEN_TAC `X` >>
     `CL_Model_LfpDatum_holeVal L D psi rhop X =
      CL_Model_LfpDatum_holeVal L D' psi rhop X` by
       simp [FUN_EQ_THM, CL_Model_LfpDatum_holeVal_def] >>
     simp [CL_Model_LfpDatum_frame_def]) >>
  `!X t c j fs. CL_Model_LfpDatum_HFits L D psi rhop X t c j fs <=>
                 CL_Model_LfpDatum_HFits L D' psi rhop X t c j fs` by
    (Q.X_GEN_TAC `X` >>
     Q.X_GEN_TAC `t` >> Q.X_GEN_TAC `c` >> Q.X_GEN_TAC `j` >>
     Q.X_GEN_TAC `fs` >> Cases_on `j < D.nctors c` >-
       (`j < D'.nctors c` by metis_tac [] >>
        `D.fields psi c j = D'.fields psi c j` by metis_tac [] >>
        `D.resIdx psi c j = D'.resIdx psi c j` by metis_tac [] >>
        simp [CL_Model_LfpDatum_HFits_def]) >>
     `~(j < D'.nctors c)` by metis_tac [] >>
     simp [CL_Model_LfpDatum_HFits_def]) >>
  `CL_Model_LfpDatum_idx L D psi rhop = CL_Model_LfpDatum_idx L D' psi rhop` by
    simp [FUN_EQ_THM, CL_Model_LfpDatum_idx_def] >>
  fs [CL_Model_LfpDatum_FitAcc_def] >>
  metis_tac []
QED
