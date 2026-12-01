Theory CL3_Model_Env_LfpAcc_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CLT_Term_Syntax CLT_Kernel_Name CLT_Semantics_Interp CL_SetTheory_Derive_Sep_1
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Core CLT_SetTheory_Derive_Sep CL3_Semantics_Inductives_HoleAcc_1
  CL3_Semantics_Inductives_HoleAcc_2 CL3_Semantics_Inductives_HoleAcc_3 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Semantics_Inductives_TeleAcc_1
  CL3_Semantics_Inductives_TeleAcc_2 CL3_Semantics_Inductives_TeleAcc_3 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_Access_1 CL3_SetModel_Access_3 CL3_SetModel_Access_5
  CL3_SetModel_Access_7 CL3_SetModel_Access_9 CL3_Model_Env_BlockLfpTup_1 CL3_Model_Env_BlockLfpTup_2
  CL3_Model_Env_LfpAcc_1 CL3_Model_Env_LfpAcc_2 CL3_Model_Env_LfpAcc_3 CL3_Model_Env_LfpAcc_4
  CL3_Model_Env_LfpAcc_5 CL3_Model_Env_LfpAcc_6 CL3_Model_Env_LfpAcc_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.LfpDatum.fitAcc_holeOp  Model_Env_LfpAcc.lean:245 *)
Theorem CL_Model_LfpDatum_fitAcc_holeOp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V).
       D.k <= D.N ==>
       (!(ord:num -> num -> num -> bool) (Af:num -> num -> num -> (num -> 'V) -> 'V).
          (!(c:num).
             c < D.N ==>
             (!(j:num).
                j < D.nctors c ==>
                (!(l:num) (tau:num -> 'V) (tau':num -> 'V).
                   CL_Semantics_TAgr D.k (ord c j) l tau tau' ==> Af c j l tau = Af c j l tau'))) ==>
          (!(c:num).
             c < D.N ==>
             (!(j:num).
                j < D.nctors c ==>
                (!(i:num) (FF:CL_Term_Term).
                   oEL i (D.fields psi c j) = SOME FF ==>
                   ord c j i ==>
                   (!(tau:num -> 'V) (tau':num -> 'V).
                      CL_Semantics_TAgr D.k (ord c j) i tau tau' ==>
                      CL_Semantics_interp L tau FF = CL_Semantics_interp L tau' FF)))) ==>
          (!(c:num).
             c < D.N ==>
             (!(j:num).
                j < D.nctors c ==>
                CL_Semantics_TeleAccP L (D.w psi) (Af c j) 0 (CL_Model_LfpDatum_MemberQ D psi)
                  (CL_Model_LfpDatum_accRel L D psi rhop)
                  (D.fields psi c j))) ==>
          (!(c:num).
             c < D.N ==>
             (!(j:num).
                j < D.nctors c ==>
                (!(X:num -> 'V) (X':num -> 'V).
                   CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X ==>
                   CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X' ==>
                   (!(fs:'V list).
                      CL_Semantics_SpineFit L (CL_Model_LfpDatum_frame L D psi rhop X) (D.fields psi c j) fs ==>
                      CL_Semantics_SpineFit L (CL_Model_LfpDatum_frame L D psi rhop X') (D.fields psi c j)
                        fs ==>
                      (!(e:CL_Term_Term).
                         MEM e (D.resIdx psi c j) ==>
                         CL_Semantics_interp L
                           (CL_Semantics_consList fs (CL_Model_LfpDatum_frame L D psi rhop X))
                           e =
                           CL_Semantics_interp L
                             (CL_Semantics_consList fs (CL_Model_LfpDatum_frame L D psi rhop X'))
                             e))))) ==>
          (?(A:'V). CL_Semantics_SmallAt L (D.w psi) A /\ CL_Model_LfpDatum_FitAcc L D psi rhop A)))
Proof
  rpt strip_tac >>
  qabbrev_tac `idx = CL_Model_LfpDatum_idx L D psi rhop` >>
  qabbrev_tac `X0 = CL_SetTheory_AccIter_emptyTup L idx` >>
  qabbrev_tac `fr = CL_Model_LfpDatum_frame L D psi rhop` >>
  qabbrev_tac `TB = \c j. CL_Semantics_teleBound L (D.w psi) (ord c j) (Af c j) 0
      (D.fields psi c j) (fr X0)` >>
  qexists_tac `CL_Model_LfpDatum_finUnion L
      (\c. CL_Model_LfpDatum_finUnion L (TB c) (D.nctors c)) D.N` >>
  conj_tac
  >- (rw [CL_Semantics_SmallAt_def] >>
      irule CL_Model_LfpDatum_finUnion_mem >> rw [] >>
      irule CL_Model_LfpDatum_finUnion_mem >> rw [] >>
      qunabbrev_tac `TB` >> simp [] >> irule CL_Semantics_teleBound_mem >> simp []) >>
  rw [CL_Model_LfpDatum_FitAcc_def, CL_Model_LfpDatum_HFits_def] >>
  `!l tau tau'. CL_Semantics_TAgr D.k (ord c j) l tau tau' ==>
      Af c j l tau = Af c j l tau'` by metis_tac [] >>
  `!i FF. oEL i (D.fields psi c j) = SOME FF ==> ord c j i ==>
      !tau tau'. CL_Semantics_TAgr D.k (ord c j) i tau tau' ==>
      CL_Semantics_interp L tau FF = CL_Semantics_interp L tau' FF`
    by (simp [] >> metis_tac []) >>
  `CL_Model_LfpDatum_accRel L D psi rhop (fr X) (fr X)`
    by (qunabbrev_tac `fr` >> irule CL_Model_LfpDatum_accRel_refl >> simp []) >>
  drule_then (qspecl_then [`D.w psi`, `D.k`, `ord c j`, `Af c j`,
      `D.fields psi c j`, `0`, `CL_Model_LfpDatum_MemberQ D psi`,
      `CL_Model_LfpDatum_accRel L D psi rhop`, `fr X`, `fs`] mp_tac)
    CL_Semantics_teleBound_support >>
  impl_tac >- (simp [] >> metis_tac []) >>
  strip_tac >>
  `CL_Semantics_TAgr D.k (ord c j) 0 (fr X) (fr X0)`
    by (rw [CL_Semantics_TAgr_def] >>
        `i = (i - D.k) + D.k` by decide_tac >>
        pop_assum (fn th => ONCE_REWRITE_TAC [th]) >>
        qunabbrev_tac `fr` >> simp [CL_Model_LfpDatum_frame_param]) >>
  `CL_Semantics_teleBound L (D.w psi) (ord c j) (Af c j) 0
     (D.fields psi c j) (fr X) = TB c j`
    by (qunabbrev_tac `TB` >> simp [] >>
        drule_then (qspecl_then [`D.w psi`, `D.k`, `ord c j`, `Af c j`,
            `D.fields psi c j`, `0`, `fr X`, `fr X0`] mp_tac) CL_Semantics_teleBound_agr >>
        impl_tac >- (simp [] >> metis_tac []) >> simp []) >>
  qabbrev_tac `P = \b. CL_Semantics_SpineFit L rhop
       (D.ids (D.k - 1 - FST (g b)) psi) (FST (SND (g b)))` >>
  qexistsl_tac [`CL_SetTheory_sep L B P`, `\b. CL_Model_LfpDatum_occOf L D psi (g b)`] >>
  simp [CL_SetTheory_mem_sep] >>
  conj_tac
  >- (rw [CL_SetTheory_Subset_def, CL_SetTheory_mem_sep] >>
      `L.Mem z (TB c j)` by metis_tac [CL_SetTheory_Subset_def] >>
      `CL_SetTheory_Subset L (TB c j) (CL_Model_LfpDatum_finUnion L (TB c) (D.nctors c))`
        by (irule CL_Model_LfpDatum_subset_finUnion >> simp []) >>
      `CL_SetTheory_Subset L (CL_Model_LfpDatum_finUnion L (TB c) (D.nctors c))
        (CL_Model_LfpDatum_finUnion L (\c. CL_Model_LfpDatum_finUnion L (TB c) (D.nctors c)) D.N)`
        by (drule_then (qspecl_then [`\c. CL_Model_LfpDatum_finUnion L (TB c) (D.nctors c)`,
                `D.N`, `c`] mp_tac) CL_Model_LfpDatum_subset_finUnion >> simp []) >>
      fs [CL_SetTheory_Subset_def] >> metis_tac []) >>
  conj_tac
  >- (rpt strip_tac >> unabbrev_all_tac >> irule CL_Model_LfpDatum_inTup_occOf >> metis_tac []) >>
  gen_tac >> disch_tac >> disch_tac >>
  `CL_Semantics_SpineFit L (fr X') (D.fields psi c j) fs`
    by (qpat_x_assum `!tau'. CL_Model_LfpDatum_accRel L D psi rhop (fr X) tau' ==>
          (!b. L.Mem b B ==> CL_Semantics_Holds L tau' (g b)) ==>
          CL_Semantics_SpineFit L tau' (D.fields psi c j) fs`
          (qspec_then `fr X'` mp_tac) >>
        impl_tac
        >- (rw [CL_Model_LfpDatum_accRel_def] >> qexistsl_tac [`X`,`X'`] >>
            qunabbrev_tac `fr` >> simp []) >>
        impl_tac >- (rpt strip_tac >> Cases_on `P b` >>
          qunabbrev_tac `P` >> qunabbrev_tac `fr` >> qunabbrev_tac `idx`
          >- metis_tac [CL_Model_LfpDatum_holds_of_inTup]
          >> metis_tac [CL_Model_LfpDatum_holds_of_nofit]) >>
        simp []) >>
  simp [] >>
  rpt strip_tac >>
  qpat_x_assum `!l. l < LENGTH (D.ids c psi) ==> ?e. oEL l (D.resIdx psi c j) = SOME e /\
      CL_Semantics_interp L (CL_Semantics_consList fs (fr X)) e = CL_SetTheory_Tower_projS L l t` (qspec_then `l` mp_tac) >> simp [] >>
  strip_tac >> qexists_tac `e` >> simp [] >>
  `MEM e (D.resIdx psi c j)` by fs [oEL_EQ_EL, EL_MEM] >>
  qunabbrev_tac `fr` >> metis_tac []
QED
