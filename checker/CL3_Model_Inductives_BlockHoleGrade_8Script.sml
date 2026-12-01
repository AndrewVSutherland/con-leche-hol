Theory CL3_Model_Inductives_BlockHoleGrade_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Verify_Denote_VClosed CLT_Kernel_Name CLT_Semantics_WellDenoted CLT_Term_Subst CLT_Semantics_Sat
  CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Env_LfpHoleOp_1 CL3_Model_Env_LfpHoleOp_2 CL3_Model_Env_LfpHoleOp_3
  CL3_Model_Env_LfpHoleOp_4 CL3_Model_Inductives_BlockLfpHoles_1 CL3_Model_Inductives_BlockLfpHoles_2
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_BlockTower_1
  CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_4
  CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6 CL3_Semantics_Tower_BlockTower_7
  CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9 CL3_Semantics_Tower_BlockTower_10
  CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12 CL3_Semantics_Tower_BlockTower_13
  CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15 CL3_Semantics_Tower_BlockTower_16
  CL3_Semantics_Tower_BlockTower_17 CL3_Model_Inductives_BlockHoleGrade_1 CL3_Model_Inductives_BlockHoleGrade_2
  CL3_Model_Inductives_BlockHoleGrade_3 CL3_Model_Inductives_BlockHoleGrade_4
  CL3_Model_Inductives_BlockHoleGrade_5 CL3_Model_Inductives_BlockHoleGrade_6
  CL3_Model_Inductives_BlockHoleGrade_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockHoleChains_facts  Model_Inductives_BlockHoleGrade.lean:765 *)
Theorem CL_Model_blockHoleChains_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(d:'V CL_Model_BlockData) (lps:CL_Name list).
          CL_Model_BlockHoleFacts L env m d lps ==>
          (!(psi:CL_Name -> num).
             (!(rhop:num -> 'V).
                CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
                (!(c:num).
                   c < CL_Model_BlockData_N d ==>
                   CL_Semantics_IdxOk L (d.uM c psi) rhop (CL_Model_BlockData_IdsM d c psi))) ==>
             (!(c:num). c < d.k ==> CL_Semantics_DomsBelow d.nP (CL_Model_BlockData_IdsM d c psi)) ==>
             (!(c:num).
                c < CL_Model_BlockData_N d ==>
                (!(j:num).
                   j < LENGTH (d.ctorsM c) ==>
                   (CL_Semantics_DomsBelow (d.nP + d.k) (CL_Model_BlockData_absF d psi c j) /\
                    (!(e:CL_Term_Term).
                       MEM e (CL_Model_BlockData_absE d psi c j) ==>
                       CL_Term_Term_bvarsBelow (d.nP + d.k + LENGTH (CL_Model_BlockData_absF d psi c j)) e)) /\
                   (!(rhop:num -> 'V).
                      CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
                      (!(X:num -> 'V).
                         CL_SetTheory_InTupleSpaceU L ((CL_Model_BlockData_toLfp d).w psi)
                           (CL_Model_BlockData_toLfp d).N
                           (CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop)
                           X ==>
                         CL_Semantics_FieldsOkB L (CL_Model_BlockData_w d psi)
                           (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop X)
                           (CL_Model_BlockData_absF d psi c j) /\
                         (!(fs:'V list).
                            CL_Semantics_SpineFit L
                              (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop X)
                              (CL_Model_BlockData_absF d psi c j)
                              fs ==>
                            (!(e:CL_Term_Term).
                               MEM e (CL_Model_BlockData_absE d psi c j) ==>
                               CL_Semantics_WellDenoted L
                                 (CL_Semantics_consList fs
                                    (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop X))
                                 e)))))) ==>
             (!(rhop:num -> 'V).
                CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
                CL_Semantics_BlockChainsOkG L (CL_Model_BlockData_N d) (CL_Model_BlockData_w d psi) rhop
                  (\(c:num). d.uM c psi)
                  (\(c:num). CL_Model_BlockData_IdsM d c psi)
                  (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi)) /\
             (!(c:num).
                c < CL_Model_BlockData_N d ==>
                (!(chain:CL_Term_Term list).
                   MEM chain (CL_Model_LfpDatum_holeChains (CL_Model_BlockData_toLfp d) psi c) ==>
                   CL_Semantics_DomsBelow (d.nP + 2) chain)))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `!c j. c < CL_Model_BlockData_N d /\ j < LENGTH (d.ctorsM c) ==>
      LENGTH (CL_Model_BlockData_absE d psi c j) =
      LENGTH (CL_Model_BlockData_IdsM d c psi)` by
    (rpt strip_tac >> simp [CL_Model_BlockData_absE_def] >>
     qpat_x_assum `CL_Model_BlockHoleFacts L env m d lps`
       (mp_tac o List.last o CONJUNCTS o REWRITE_RULE [CL_Model_BlockHoleFacts_def]) >>
     disch_then (qspecl_then [`psi`, `c`] mp_tac) >> simp []) >>
  `d.k <= CL_Model_BlockData_N d` by simp [CL_Model_BlockData_N_def] >>
  conj_tac
  >- (rpt strip_tac >>
      mp_tac (Q.SPECL [`CL_Model_BlockData_toLfp d`, `psi`, `rhop`]
                (UNDISCH (SPEC_ALL CL_Model_LfpDatum_holeChains_ok))) >>
      simp [CL_Model_BlockData_toLfp_def, CL_Model_LfpDatum_HoleTmOk_def,
            CL_Semantics_BlockIdxOk_def] >>
      impl_tac
      >- (rpt strip_tac >>
          qpat_x_assum `!rhop. _ ==> !c. _ ==> CL_Semantics_IdxOk _ _ _ _`
            (qspec_then `rhop` mp_tac) >> simp [CL_Semantics_IdxOk_def]) >>
      impl_tac
      >- (rpt strip_tac >>
          qpat_x_assum `!c. _ ==> !j. _ ==> _ /\ _` (qspec_then `c` mp_tac) >>
          simp [] >> disch_then (qspec_then `j` mp_tac) >>
          simp [CL_Model_BlockData_toLfp_def]) >>
      simp []) >>
  rpt strip_tac >>
  mp_tac (Q.SPECL [`CL_Model_BlockData_toLfp d`, `psi`, `(d:'V CL_Model_BlockData).nP`]
                  CL_Model_LfpDatum_holeChains_below) >>
  simp [CL_Model_BlockData_toLfp_def] >>
  disch_then (qspec_then `c` mp_tac) >>
  impl_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!c. _ ==> !j. _ ==> _ /\ _` (qspec_then `c` mp_tac) >>
      simp [] >> disch_then (qspec_then `j` mp_tac) >> simp []) >>
  fs [CL_Model_BlockData_toLfp_def]
QED
