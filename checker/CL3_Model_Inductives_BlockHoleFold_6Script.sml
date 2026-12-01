Theory CL3_Model_Inductives_BlockHoleFold_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CLT_Term_Syntax CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs
  CL_Semantics_Sat_1 CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CL3_SetModel_Access_1 CL3_SetModel_Access_3 CL3_SetModel_Access_5 CL3_SetModel_Access_7 CL3_SetModel_Access_9
  CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3
  CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6
  CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9
  CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12
  CL3_Semantics_Tower_BlockTower_13 CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15
  CL3_Semantics_Tower_BlockTower_16 CL3_Semantics_Tower_BlockTower_17 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TaggedSum_1 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_BlockLfpHoles_1 CL3_Model_Inductives_BlockLfpHoles_2
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Env_LfpHoleOp_1
  CL3_Model_Env_LfpHoleOp_2 CL3_Model_Env_LfpHoleOp_3 CL3_Model_Env_LfpHoleOp_4
  CL3_Model_Inductives_BlockHoleFold_1 CL3_Model_Inductives_BlockHoleFold_2
  CL3_Model_Inductives_BlockHoleFold_3 CL3_Model_Inductives_BlockHoleFold_4
  CL3_Model_Inductives_BlockHoleFold_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockHoleFold_params  Model_Inductives_BlockHoleFold.lean:498 *)
Theorem CL_Model_blockHoleFold_params:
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
             (!(c:num). c < d.k ==> LENGTH (d.ppsM c psi) = d.nP + LENGTH (CL_Model_BlockData_IdsM d c psi)) ==>
             (!(m:num).
                m < d.k ==>
                CL_Model_BlockData_IdsM d m psi = [] ==>
                (!(rhop:num -> 'V).
                   CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
                   CL_Semantics_BlockIdxOk L d.k (\(c:num). d.uM c psi) rhop
                     (\(c:num). CL_Model_BlockData_IdsM d c psi)) ==>
                (!(rhop:num -> 'V).
                   CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
                   CL_Semantics_BlockChainsOkG L d.k (CL_Model_BlockData_w d psi) rhop
                     (\(c:num). d.uM c psi)
                     (\(c:num). CL_Model_BlockData_IdsM d c psi)
                     (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi)) ==>
                (!(rhop:num -> 'V).
                   CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
                   CL_SetTheory_AccW L (CL_Model_BlockData_w d psi) d.k
                     (CL_Semantics_blockIdx L (\(c:num). d.uM c psi) rhop
                        (\(c:num). CL_Model_BlockData_IdsM d c psi))
                     (CL_Semantics_blockPhiG L d.k (CL_Model_BlockData_w d psi) rhop (\(c:num). d.uM c psi)
                        (\(c:num). CL_Model_BlockData_IdsM d c psi)
                        (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi))) ==>
                (!(rhop:num -> 'V).
                   CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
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
                                   CL_Term_instInhabitedTerm))))) ==>
                (!(rho:num -> 'V) (ts:'V list).
                   CL_Semantics_SpineFit L rho (d.ppsM m psi) ts ==>
                   FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho (A m psi)) ts =
                     CL_SetTheory_Tower_sumSet L (CL_Model_BlockData_w d psi)
                       (CL_Semantics_sumFibre L (CL_Model_BlockData_w d psi) (CL_Semantics_consList ts rho)
                          (CL_Semantics_rChains 0 0 (CL_Model_BlockData_Fss d m psi)
                             (CL_Model_BlockData_Ess d m psi))))))))
Proof
  rpt strip_tac >>
  `LENGTH (d.ppsM m psi) = d.nP` by
    (qpat_x_assum `!c. c < d.k ==> LENGTH _ = _` (qspec_then `m` mp_tac) >> simp []) >>
  `LENGTH ts = d.nP` by
    (mp_tac (Q.SPEC `L` CL_Semantics_SpineFit_length_eq) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`d.ppsM m psi`, `rho`, `ts`] mp_tac) >> simp []) >>
  `TAKE d.nP (d.ppsM m psi) = d.ppsM m psi` by
    simp [TAKE_LENGTH_TOO_LONG] >>
  `CL_Semantics_Sat L (REVERSE (d.ppsM m psi)) (CL_Semantics_consList ts rho)` by
    (mp_tac (Q.SPEC `L` CL_Model_sat_of_spineFit) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`d.ppsM m psi`, `ts`, `[]`, `rho`] mp_tac) >>
     simp [CL_Semantics_Sat_nil]) >>
  `CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi))
      (CL_Semantics_consList ts rho)` by
    (qpat_x_assum `CL_Model_BlockHoleFacts _ _ _ _ _`
       (fn th => mp_tac (List.nth (CONJUNCTS (REWRITE_RULE [CL_Model_BlockHoleFacts_def] th), 5))) >>
     disch_then (qspecl_then [`psi`, `m`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `CL_Semantics_consList ts rho` mp_tac) >>
     simp [CL_Model_BlockData_toLfp_def]) >>
  `CL_Semantics_frameIdx d.nP (CL_Semantics_consList ts rho) = ts` by
    metis_tac [CL_Semantics_frameIdx_consList'] >>
  `CL_Semantics_shiftE d.nP 0 (CL_Semantics_consList ts rho) = rho` by
    metis_tac [CL_Semantics_shiftE_consList] >>
  mp_tac (Q.SPEC `L` CL_Model_blockHoleFold) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`env`, `mo`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`d`, `lps`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`A`, `psi`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `CL_Semantics_consList ts rho` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- (first_x_assum irule >> first_assum ACCEPT_TAC) >>
  impl_tac >- (first_x_assum irule >> first_assum ACCEPT_TAC) >>
  impl_tac >- (first_x_assum irule >> first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `m` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >-
    (qpat_x_assum `!rp. CL_Semantics_Sat _ _ rp ==> !(j:num). _`
       (qspec_then `CL_Semantics_consList ts rho` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then ACCEPT_TAC) >>
  disch_then (qspec_then `[]` mp_tac) >>
  simp [CL_Semantics_consList_def, CL_Semantics_SpineFit_def]
QED
