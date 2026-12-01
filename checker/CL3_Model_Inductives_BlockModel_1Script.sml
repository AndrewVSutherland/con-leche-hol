Theory CL3_Model_Inductives_BlockModel_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CLT_Term_Syntax CLT_SetTheory_Derive_Pt CLT_Kernel_Name CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpTuple CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_SetModel_TupleTower CLT_SetTheory_Derive_Tg CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2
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
  CL3_Semantics_Tower_TowerKit_14 CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3
  CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7
  CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_SetModel_TaggedSum_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem staged_spine_transfer:
  !A B L rho xs. CL_SetTheory L /\ LENGTH A = LENGTH B /\
  (!f. CL_Semantics_Sat L (REVERSE A) f <=> CL_Semantics_Sat L (REVERSE B) f) /\
  CL_Semantics_SpineFit L rho A xs ==>
  CL_Semantics_SpineFit L rho B xs
Proof
  rpt gen_tac >> strip_tac >>
  `LENGTH xs = LENGTH A` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  drule_then (qspecl_then [`A`, `B`] mp_tac) CL_Model_spineFit_iff_of_sat_iff >>
  simp [] >> disch_then (qspecl_then [`rho`, `xs`] mp_tac) >> simp []
QED

Theorem staged_sumMkAV_fold:
  !L w j ds n Fss rho ass fs.
    CL_SetTheory L /\ w <> 0 /\
    CL_Semantics_SpineFit L rho (TAKE n ds) ass /\
    CL_Semantics_SpineFit L (CL_Semantics_consList ass rho) (DROP n ds) fs /\
    CL_Semantics_SumFieldsOkB L w (CL_Semantics_consList ass rho) Fss /\
    oEL j Fss = SOME (DROP n ds ++ [CL_Semantics_idxEqAV []]) ==>
    FOLDL (CL_SetTheory_app L)
      (CL_Semantics_interp L rho (CL_Semantics_sumMkAV w j ds (DROP n ds) Fss)) (ass ++ fs) =
    CL_SetTheory_Tower_inj L j (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L]))
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`L`] mp_tac CL_Semantics_sumMkAV_fold >>
  impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
  disch_then (qspecl_then [`w`, `j`] mp_tac) >>
  impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
  disch_then (qspecl_then [`TAKE n ds`, `DROP n ds`, `Fss`, `rho`, `ass`, `fs`] mp_tac) >>
  simp []
QED

(* Lean: ConLeche.Model.blockModelAt_of_stages  Model_Inductives_BlockModel.lean:31 *)
Theorem CL_Model_blockModelAt_of_stages:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mo:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env mo ==>
       (!(names:CL_Name list) (d:'V CL_Model_BlockData).
          d.memberNames = names ==>
          (!(psi:CL_Name -> num) (c:num) (j:num) (fs:'V list).
             d.inj psi c j fs =
               (if CL_Model_BlockData_w d psi = 0 then
                  CL_SetTheory_pt L
                else
                  CL_SetTheory_Tower_inj L j (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])))) ==>
          (!(psi:CL_Name -> num) (c:num). LENGTH (CL_Model_BlockData_Fss d c psi) = LENGTH (d.ctorsM c)) ==>
          0 < CL_Model_BlockData_N d ==>
          (!(psi:CL_Name -> num) (c:num).
             c < CL_Model_BlockData_N d ==>
             LENGTH (d.ppsM c psi) = d.nP + LENGTH (CL_Model_BlockData_IdsM d c psi)) ==>
          (!(psi:CL_Name -> num) (rhop:num -> 'V).
             CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
             (!(c:num).
                c < CL_Model_BlockData_N d ==>
                CL_Semantics_IdxOk L (d.uM c psi) rhop (CL_Model_BlockData_IdsM d c psi))) ==>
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
                              x = d.inj psi c j fs)))))) ==>
          (!(psi:CL_Name -> num) (rhop:num -> 'V).
             CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
             CL_SetTheory_MapsTuple L (CL_Model_BlockData_w d psi) (CL_Model_BlockData_N d)
               (CL_Model_BlockData_idx L d psi rhop)
               (d.Phi psi rhop)) ==>
          (!(psi:CL_Name -> num) (rhop:num -> 'V).
             CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
             (?(A:'V).
                (CL_Model_BlockData_w d psi <> 0 ==>
                 L.Mem A (CL_SetTheory_tg L (CL_Model_BlockData_w d psi))) /\
                CL_Model_LfpDatum_FitAcc L (CL_Model_BlockData_toLfp d) psi rhop A)) ==>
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
                        CL_Model_BlockData_DeclaredFit L d psi rhop t c j fs)))) ==>
          (!(Chs:(CL_Name -> num) -> num -> CL_Term_Term list list).
             (!(mm:num).
                mm < d.k ==>
                (!(psi:CL_Name -> num).
                   mo (CL_Model_BlockData_memberName d mm) psi =
                     CL_Semantics_blockTyG (CL_Model_BlockData_N d) (CL_Model_BlockData_w d psi)
                       (\(c:num). d.uM c psi)
                       (\(c:num). CL_Model_BlockData_IdsM d c psi)
                       (Chs psi)
                       (d.ppsM mm psi)
                       mm)) ==>
             (!(psi:CL_Name -> num) (rhop:num -> 'V).
                CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
                CL_Semantics_BlockChainsOkG L (CL_Model_BlockData_N d) (CL_Model_BlockData_w d psi) rhop
                  (\(c:num). d.uM c psi)
                  (\(c:num). CL_Model_BlockData_IdsM d c psi)
                  (Chs psi) /\
                (!(X:num -> 'V).
                   CL_SetTheory_InTupleSpace L (CL_Model_BlockData_w d psi) (CL_Model_BlockData_N d)
                     (CL_Model_BlockData_idx L d psi rhop)
                     X ==>
                   (!(c:num).
                      c < CL_Model_BlockData_N d ==>
                      CL_Semantics_blockPhiG L (CL_Model_BlockData_N d) (CL_Model_BlockData_w d psi) rhop
                        (\(c1:num). d.uM c1 psi)
                        (\(c1:num). CL_Model_BlockData_IdsM d c1 psi)
                        (Chs psi)
                        X
                        c =
                        d.Phi psi rhop X c))) ==>
             (!(psi:CL_Name -> num) (c:num).
                c < CL_Model_BlockData_N d ==>
                (!(rho:num -> 'V).
                   CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho <=>
                     CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM c psi))) rho)) ==>
             (!(c:num).
                c < CL_Model_BlockData_N d ==>
                (!(j:num) (ctor:CL_ConstantVal # num).
                   oEL j (d.ctorsM c) = SOME ctor ==>
                   (!(psi:CL_Name -> num).
                      mo (FST ctor).name psi =
                        CL_Semantics_sumMkAV (CL_Model_BlockData_w d psi) j (d.dsF c j psi)
                          (DROP d.nP (d.dsF c j psi))
                          (CL_Semantics_uChains (CL_Model_BlockData_Fss d c psi))))) ==>
             (!(psi:CL_Name -> num) (c:num) (j:num).
                j < LENGTH (d.ctorsM c) ==>
                CL_List_getD (CL_Model_BlockData_Fss d c psi) j [] = DROP d.nP (d.dsF c j psi)) ==>
             (!(psi:CL_Name -> num) (c:num) (j:num).
                j < LENGTH (d.ctorsM c) ==>
                LENGTH (d.dsF c j psi) = d.nP + LENGTH (CL_List_getD (CL_Model_BlockData_Fss d c psi) j [])) ==>
             (!(psi:CL_Name -> num) (c:num) (j:num).
                c < CL_Model_BlockData_N d ==>
                j < LENGTH (d.ctorsM c) ==>
                (!(rho:num -> 'V).
                   CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho <=>
                     CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.dsF c j psi))) rho)) ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V).
                CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho ==>
                (!(c:num).
                   c < CL_Model_BlockData_N d ==>
                   CL_Semantics_SumFieldsOkB L (CL_Model_BlockData_w d psi) rho
                     (CL_Semantics_uChains (CL_Model_BlockData_Fss d c psi)))) ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V).
                CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho ==>
                (!(c:num).
                   c < CL_Model_BlockData_N d ==>
                   (!(j:num).
                      j < LENGTH (d.ctorsM c) ==>
                      (!(fs:'V list).
                         CL_Semantics_SpineFit L rho (CL_List_getD (CL_Model_BlockData_Fss d c psi) j []) fs ==>
                         CL_Semantics_SpineFit L rho (CL_Model_BlockData_IdsM d c psi)
                           (MAP (CL_Semantics_interp L (CL_Semantics_consList fs rho))
                              (CL_List_getD (CL_Model_BlockData_Ess d c psi) j [])))))) ==>
             CL_Model_BlockModelAt L env mo names d)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `!psi c. c < CL_Model_BlockData_N d ==> LENGTH (TAKE d.nP (d.ppsM c psi)) = d.nP` by
    (rpt strip_tac >> irule LENGTH_TAKE >>
     qpat_x_assum `!psi c. _ ==> LENGTH (d.ppsM c psi) = _`
       (qspecl_then [`psi`, `c`] mp_tac) >> simp []) >>
  `!psi. LENGTH (CL_Model_BlockData_params d psi) = d.nP` by
    fs [CL_Model_BlockData_params_def] >>
  `!psi c rho xs. c < CL_Model_BlockData_N d ==>
     CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi) xs ==>
     CL_Semantics_SpineFit L rho (TAKE d.nP (d.ppsM c psi)) xs` by
    (rpt strip_tac >>
     MATCH_MP_TAC (Q.SPECL [`CL_Model_BlockData_params d psi`, `TAKE d.nP (d.ppsM c psi)`, `L`, `rho`, `xs`] staged_spine_transfer) >>
     simp []) >>
  `!psi c j rho xs. c < CL_Model_BlockData_N d ==> j < LENGTH (d.ctorsM c) ==>
     CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi) xs ==>
     CL_Semantics_SpineFit L rho (TAKE d.nP (d.dsF c j psi)) xs` by
    (rpt strip_tac >>
     `LENGTH (TAKE d.nP (d.dsF c j psi)) = d.nP` by
       (irule LENGTH_TAKE >>
        qpat_x_assum `!psi c j. _ ==> LENGTH (d.dsF c j psi) = _`
          (qspecl_then [`psi`, `c`, `j`] mp_tac) >> simp []) >>
     MATCH_MP_TAC (Q.SPECL [`CL_Model_BlockData_params d psi`, `TAKE d.nP (d.dsF c j psi)`, `L`, `rho`, `xs`] staged_spine_transfer) >>
     simp []) >>
  PURE_REWRITE_TAC [CL_Model_BlockModelAt_def] >> rpt conj_tac >>
  TRY (FIRST_ASSUM ACCEPT_TAC)
  >- ((* Member leaf. *)
      rpt strip_tac >>
      `mm < CL_Model_BlockData_N d` by (simp [CL_Model_BlockData_N_def] >> decide_tac) >>
      `CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) (CL_Semantics_consList ass rho)` by
        metis_tac [CL_Model_BlockData_satOfSpine] >>
      `LENGTH is = LENGTH (CL_Model_BlockData_IdsM d mm psi)` by
        metis_tac [CL_Semantics_SpineFit_length_eq] >>
      `CL_Semantics_SpineFit L rho (d.ppsM mm psi) (ass ++ is)` by
        (`CL_Semantics_SpineFit L rho
           (TAKE d.nP (d.ppsM mm psi) ++ CL_Model_BlockData_IdsM d mm psi) (ass ++ is)` by
           (irule CL_Semantics_SpineFit_append >> simp []) >>
         fs [CL_Model_BlockData_IdsM_def]) >>
      `CL_Semantics_shiftE (LENGTH (CL_Model_BlockData_IdsM d mm psi)) 0
         (CL_Semantics_consList (ass ++ is) rho) = CL_Semantics_consList ass rho` by
        (qspecl_then [`is`, `0`, `CL_Semantics_consList ass rho`] mp_tac CL_Semantics_shiftE_consList_add >>
         simp [CL_Semantics_consList_append, CL_Semantics_shiftE_zero_zero]) >>
      `CL_Semantics_frameIdx (LENGTH (CL_Model_BlockData_IdsM d mm psi))
         (CL_Semantics_consList (ass ++ is) rho) = is` by
        (irule CL_Semantics_frameIdx_of >> simp []) >>
      `CL_Semantics_BlockBaseG L (CL_Model_BlockData_N d) (CL_Model_BlockData_w d psi)
         (CL_Semantics_consList (ass ++ is) rho) (\c. d.uM c psi)
         (\c. CL_Model_BlockData_IdsM d c psi) (Chs psi) mm` by
        (simp [CL_Semantics_BlockBaseG_def, CL_Semantics_BlockIdxOk_def] >>
         qpat_x_assum `!psi rhop. _ ==> CL_Semantics_BlockChainsOkG _ _ _ _ _ _ _ /\ _`
           (qspecl_then [`psi`, `CL_Semantics_consList ass rho`] mp_tac) >> simp []) >>
      simp [CL_Semantics_blockTyG_fold, CL_Model_BlockData_tup_def, CL_Semantics_blockFamG_def] >>
      AP_THM_TAC >> AP_TERM_TAC >>
      `CL_Semantics_blockIdx L (\c. d.uM c psi) (CL_Semantics_consList ass rho)
         (\c. CL_Model_BlockData_IdsM d c psi) =
       CL_Model_BlockData_idx L d psi (CL_Semantics_consList ass rho)` by
         simp [FUN_EQ_THM, CL_Semantics_blockIdx_def, CL_Model_BlockData_idx_def] >>
      simp [] >> irule CL_SetTheory_lfpTuple_congr >> simp [] >>
      qpat_x_assum `!psi rhop. _ ==> CL_Semantics_BlockChainsOkG _ _ _ _ _ _ _ /\ _`
        (qspecl_then [`psi`, `CL_Semantics_consList ass rho`] mp_tac) >> simp [])
  >- ((* Constructor leaf. *)
      rpt strip_tac >>
      `j < LENGTH (d.ctorsM c)` by fs [oEL_EQ_EL] >>
      `CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) (CL_Semantics_consList ass rho)` by
        metis_tac [CL_Model_BlockData_satOfSpine] >>
      `mo (FST ctor).name psi =
       CL_Semantics_sumMkAV (CL_Model_BlockData_w d psi) j (d.dsF c j psi)
         (DROP d.nP (d.dsF c j psi)) (CL_Semantics_uChains (CL_Model_BlockData_Fss d c psi))` by
        metis_tac [] >>
      simp [] >> Cases_on `CL_Model_BlockData_w d psi = 0` >>
      simp [CL_Semantics_sumMkAV_zero, CL_Semantics_foldl_app_pt'] >>
      `CL_List_getD (CL_Model_BlockData_Fss d c psi) j [] = DROP d.nP (d.dsF c j psi)` by simp [] >>
      `CL_Semantics_SpineFit L (CL_Semantics_consList ass rho) (DROP d.nP (d.dsF c j psi)) fs` by fs [] >>
      `oEL j (CL_Semantics_uChains (CL_Model_BlockData_Fss d c psi)) =
         SOME (DROP d.nP (d.dsF c j psi) ++ [CL_Semantics_idxEqAV []])` by
        (simp [CL_Semantics_uChains_getElemQ] >>
         `oEL j (CL_Model_BlockData_Fss d c psi) = SOME (EL j (CL_Model_BlockData_Fss d c psi))` by
           simp [oEL_EQ_EL] >>
         fs [CL_List_getD_def, CL_Option_getD_def]) >>
      irule staged_sumMkAV_fold >> simp [])
  >- (rpt strip_tac >> simp [])
  >- ((* Injectivity at nonzero width. *)
      rpt (gen_tac ORELSE disch_tac) >>
      qpat_x_assum `d.inj psi c j fs = d.inj psi c j' fs'` mp_tac >>
      simp [] >> disch_then (mp_tac o MATCH_MP (UNDISCH (SPEC_ALL CL_SetTheory_Tower_inj_inj))) >>
      strip_tac >> gvs [] >>
      `fs ++ [CL_SetTheory_pt L] = fs' ++ [CL_SetTheory_pt L]` by
        (irule CL_SetTheory_Tower_mkTower_inj >> simp [] >> qexists_tac `L` >> simp []) >>
      fs [APPEND_11])
QED
