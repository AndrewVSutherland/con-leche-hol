Theory CL3_Model_Inductives_BlockRep_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Derive_LfpTuple CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_SetTheory_Derive_Tg CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
  CL3_SetModel_Access_1 CL3_SetModel_Access_3 CL3_SetModel_Access_5 CL3_SetModel_Access_7 CL3_SetModel_Access_9
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockModelAt  Model_Inductives_BlockRep.lean:280 *)
Definition CL_Model_BlockModelAt_def:
  CL_Model_BlockModelAt (L:'V CL_SetTheory_ops) (env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (names:CL_Name list)
    (d:'V CL_Model_BlockData) <=>
    d.memberNames = names /\
    (!(psi:CL_Name -> num) (rhop:num -> 'V).
       CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
       (!(c:num).
          c < CL_Model_BlockData_N d ==>
          CL_Semantics_IdxOk L (d.uM c psi) rhop (CL_Model_BlockData_IdsM d c psi))) /\
    (!(psi:CL_Name -> num) (rhop:num -> 'V).
       CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
       CL_SetTheory_MapsTuple L (CL_Model_BlockData_w d psi) (CL_Model_BlockData_N d)
         (CL_Model_BlockData_idx L d psi rhop)
         (d.Phi psi rhop)) /\
    (!(psi:CL_Name -> num) (rhop:num -> 'V).
       CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
       (?(A:'V).
          (CL_Model_BlockData_w d psi <> 0 ==> L.Mem A (CL_SetTheory_tg L (CL_Model_BlockData_w d psi))) /\
          CL_Model_LfpDatum_FitAcc L (CL_Model_BlockData_toLfp d) psi rhop A)) /\
    (!(psi:CL_Name -> num) (rhop:num -> 'V).
       CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
       (!(X:num -> 'V).
          CL_SetTheory_InTupleSpace L (CL_Model_BlockData_w d psi) (CL_Model_BlockData_N d)
            (CL_Model_BlockData_idx L d psi rhop)
            X ==>
          (!(c:num).
             c < CL_Model_BlockData_N d ==>
             (!(t:'V).
                L.Mem t (CL_Model_BlockData_idx L d psi rhop c) ==>
                (!(x:'V).
                   L.Mem x (CL_SetTheory_app L (d.Phi psi rhop X c) t) <=>
                     (?(j:num) (fs:'V list).
                        CL_Model_LfpDatum_HFits L (CL_Model_BlockData_toLfp d) psi rhop X t c j fs /\
                        x = d.inj psi c j fs)))))) /\
    (!(mm:num).
       mm < d.k ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V) (ass:'V list) (is:'V list).
          CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi) ass ==>
          CL_Semantics_SpineFit L (CL_Semantics_consList ass rho) (CL_Model_BlockData_IdsM d mm psi) is ==>
          FOLDL (CL_SetTheory_app L)
            (CL_Semantics_interp L rho (m (CL_Model_BlockData_memberName d mm) psi))
            (ass ++ is) =
            CL_SetTheory_app L
              (CL_SetTheory_lfpTuple L (CL_Model_BlockData_w d psi) (CL_Model_BlockData_N d)
                 (CL_Model_BlockData_idx L d psi (CL_Semantics_consList ass rho))
                 (d.Phi psi (CL_Semantics_consList ass rho))
                 mm)
              (CL_Model_BlockData_tup L d psi mm is))) /\
    (!(c:num).
       c < CL_Model_BlockData_N d ==>
       (!(j:num) (ctor:CL_ConstantVal # num).
          oEL j (d.ctorsM c) = SOME ctor ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V) (ass:'V list) (fs:'V list).
             CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi) ass ==>
             CL_Semantics_SpineFit L (CL_Semantics_consList ass rho)
               (CL_List_getD (CL_Model_BlockData_Fss d c psi) j [])
               fs ==>
             FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho (m (FST ctor).name psi)) (ass ++ fs) =
               d.inj psi c j fs))) /\
    (!(psi:CL_Name -> num) (rhop:num -> 'V).
       CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
       (!(c:num).
          c < CL_Model_BlockData_N d ==>
          (!(j:num).
             j < LENGTH (d.ctorsM c) ==>
             (!(fs:'V list).
                CL_Semantics_SpineFit L rhop (CL_List_getD (CL_Model_BlockData_Fss d c psi) j []) fs ==>
                CL_Semantics_SpineFit L rhop (CL_Model_BlockData_IdsM d c psi)
                  (MAP (CL_Semantics_interp L (CL_Semantics_consList fs rhop))
                     (CL_List_getD (CL_Model_BlockData_Ess d c psi) j [])))))) /\
    (!(psi:CL_Name -> num) (rhop:num -> 'V).
       CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
       (!(c:num).
          c < CL_Model_BlockData_N d ==>
          (!(t:'V).
             L.Mem t (CL_Model_BlockData_idx L d psi rhop c) ==>
             (!(j:num) (fs:'V list).
                CL_Model_LfpDatum_HFits L (CL_Model_BlockData_toLfp d) psi rhop
                  (CL_SetTheory_lfpTuple L (CL_Model_BlockData_w d psi) (CL_Model_BlockData_N d)
                     (CL_Model_BlockData_idx L d psi rhop)
                     (d.Phi psi rhop))
                  t
                  c
                  j
                  fs <=>
                  CL_Model_BlockData_DeclaredFit L d psi rhop t c j fs)))) /\
    (!(psi:CL_Name -> num).
       CL_Model_BlockData_w d psi = 0 ==>
       (!(c:num) (j:num) (fs:'V list). d.inj psi c j fs = CL_SetTheory_pt L)) /\
    (!(psi:CL_Name -> num).
       CL_Model_BlockData_w d psi <> 0 ==>
       (!(c:num).
          c < CL_Model_BlockData_N d ==>
          (!(j:num) (fs:'V list) (j':num) (fs':'V list).
             j < LENGTH (d.ctorsM c) ==>
             j' < LENGTH (d.ctorsM c) ==>
             LENGTH fs = LENGTH (CL_List_getD (CL_Model_BlockData_Fss d c psi) j []) ==>
             LENGTH fs' = LENGTH (CL_List_getD (CL_Model_BlockData_Fss d c psi) j' []) ==>
             d.inj psi c j fs = d.inj psi c j' fs' ==>
             j = j' /\ fs = fs')))
End

Theorem blockModelAt_toLfp_projections[local]:
  (CL_Model_BlockData_toLfp d).w = CL_Model_BlockData_w d /\
  (CL_Model_BlockData_toLfp d).N = CL_Model_BlockData_N d /\
  (CL_Model_BlockData_toLfp d).Phi = d.Phi /\
  (CL_Model_BlockData_toLfp d).inj = d.inj /\
  CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop =
    CL_Model_BlockData_idx L d psi rhop
Proof
  simp [CL_Model_BlockData_toLfp_def, CL_Model_LfpDatum_idx_def,
        CL_Model_BlockData_idx_def, FUN_EQ_THM]
QED

(* Lean: ConLeche.Model.BlockModelAt.acc  Model_Inductives_BlockRep.lean:348 *)
Theorem CL_Model_BlockModelAt_acc:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(names:CL_Name list) (d:'V CL_Model_BlockData).
          CL_Model_BlockModelAt L env m names d ==>
          (!(psi:CL_Name -> num) (rhop:num -> 'V).
             CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
             CL_SetTheory_AccW L (CL_Model_BlockData_w d psi) (CL_Model_BlockData_N d)
               (CL_Model_BlockData_idx L d psi rhop)
               (d.Phi psi rhop))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_BlockModelAt _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_BlockModelAt_def]) >>
  qpat_x_assum `!psi rhop. CL_Semantics_Sat _ _ _ ==> ?A. _`
    (qspecl_then [`psi`,`rhop`] mp_tac) >>
  simp [] >> strip_tac >>
  rw [CL_SetTheory_AccW_def] >> qexists_tac `A` >> simp [] >>
  drule CL_Model_LfpDatum_FitAcc_accTuple >>
  disch_then (qspecl_then [`CL_Model_BlockData_toLfp d`,`psi`,`rhop`,`A`] mp_tac) >>
  simp [blockModelAt_toLfp_projections] >>
  disch_then irule >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> gen_tac >>
  first_x_assum (qspecl_then [`psi`, `rhop`] mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.BlockModelAt.closed  Model_Inductives_BlockRep.lean:355 *)
Theorem CL_Model_BlockModelAt_closed:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(names:CL_Name list) (d:'V CL_Model_BlockData).
          CL_Model_BlockModelAt L env m names d ==>
          (!(psi:CL_Name -> num) (rhop:num -> 'V).
             CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
             (?(L1:num -> 'V).
                CL_SetTheory_IsClosedTuple L (CL_Model_BlockData_w d psi) (CL_Model_BlockData_N d)
                  (CL_Model_BlockData_idx L d psi rhop)
                  (d.Phi psi rhop)
                  L1))))
Proof
  rpt strip_tac >>
  `CL_SetTheory_AccW L (CL_Model_BlockData_w d psi) (CL_Model_BlockData_N d)
     (CL_Model_BlockData_idx L d psi rhop) (d.Phi psi rhop)` by
    metis_tac [CL_Model_BlockModelAt_acc] >>
  irule CL_SetTheory_AccW_closed >> fs [CL_Model_BlockModelAt_def]
QED

(* Lean: ConLeche.Model.BlockModelAt.mono  Model_Inductives_BlockRep.lean:362 *)
Theorem CL_Model_BlockModelAt_mono:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(names:CL_Name list) (d:'V CL_Model_BlockData).
          CL_Model_BlockModelAt L env m names d ==>
          (!(psi:CL_Name -> num) (rhop:num -> 'V).
             CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
             CL_SetTheory_MonoTuple L (CL_Model_BlockData_w d psi) (CL_Model_BlockData_N d)
               (CL_Model_BlockData_idx L d psi rhop)
               (d.Phi psi rhop))))
Proof
  rpt strip_tac >>
  irule CL_SetTheory_AccW_mono >>
  metis_tac [CL_Model_BlockModelAt_acc]
QED
