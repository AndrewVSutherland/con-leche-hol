Theory CL3_Model_Inductives_BlockRecPreRun_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CL_Model_OpenedCtx_1 CLT_Term_Syntax CL_Semantics_Sat_1 CLT_Semantics_WellDenoted
  CLT_Semantics_Tower_TowerKit CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Currency
  CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_IndTele_1 CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.prefixDoms_graded_of_tower  Model_Inductives_BlockRecPreRun.lean:760 *)
Theorem CL_Model_prefixDoms_graded_of_tower:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rds:CL_Term_Term list) (cc:CL_Term_Term) (rP:num).
       rP <= LENGTH rds ==>
       (!(rho:num -> 'V). CL_Semantics_WellDenoted L rho (CL_Semantics_mkPisAV rds cc)) ==>
       (!(l:num).
          l < rP ==>
          (!(rho:num -> 'V) (ys:'V list).
             CL_Semantics_SpineFit L rho (TAKE l (TAKE rP rds)) ys ==>
             CL_Model_WellDenotedTy L (CL_Semantics_consList ys rho)
               (CL_List_getD (TAKE rP rds) l CL_Term_instInhabitedTerm))))
Proof
  rpt strip_tac >>
  `l < LENGTH rds` by decide_tac >>
  `CL_Model_PiTeleAV (LENGTH rds) (CL_Semantics_mkPisAV rds cc)
     (REVERSE rds) cc` by
    simp [CL_Model_piTeleAV_of_stripPisAV, CL_Model_stripPisAV_mkPisAV] >>
  `TAKE l (TAKE rP rds) = TAKE l rds` by simp [TAKE_TAKE_T, LESS_IMP_LESS_OR_EQ] >>
  `DROP (LENGTH rds - l) (REVERSE rds) = REVERSE (TAKE l rds)` by
    (SUBST1_TAC (Q.SPECL [`rds`, `l`] CL_Model_reverse_map_take_drop) >>
     simp [DROP_APPEND2]) >>
  `CL_Semantics_Sat L (REVERSE (TAKE l rds)) (CL_Semantics_consList ys rho)` by
    (qpat_assum `CL_SetTheory L` (fn h =>
       qspecl_then [`TAKE l rds`, `ys`, `[]`, `rho`] mp_tac
         (MATCH_MP CL_Model_sat_of_spineFit h)) >>
     simp [CL_Semantics_Sat_nil] >> fs []) >>
  `LENGTH (TAKE rP rds) = rP` by simp [LENGTH_TAKE] >>
  `CL_List_getD (TAKE rP rds) l CL_Term_instInhabitedTerm = EL l rds` by
    simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def, EL_TAKE] >>
  `CL_List_getD (REVERSE rds) (LENGTH rds - 1 - l)
     CL_Term_instInhabitedTerm = EL l rds` by
    (irule CL_Model_getD_reverse_of_peel >> simp [oEL_THM]) >>
  qpat_assum `CL_SetTheory L` (fn h =>
    qspecl_then [`LENGTH rds`, `CL_Semantics_mkPisAV rds cc`, `REVERSE rds`, `cc`] mp_tac
      (MATCH_MP CL_Model_piTeleAV_graded h)) >> simp [] >>
  disch_then (qspec_then `[]` mp_tac) >> simp [] >>
  disch_then (mp_tac o CONJUNCT1) >>
  disch_then (qspec_then `l` mp_tac) >> simp [] >>
  disch_then (qspec_then `CL_Semantics_consList ys rho` mp_tac) >> simp [] >>
  `LENGTH rds - (l + 1) = LENGTH rds - 1 - l` by decide_tac >>
  metis_tac []
QED
