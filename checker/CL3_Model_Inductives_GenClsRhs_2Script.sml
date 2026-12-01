Theory CL3_Model_Inductives_GenClsRhs_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Prelude CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_SetTheory_Derive_TypeU
  CLT_Verify_Denote_VClosed CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_ClassRecKit_1 CL3_Model_Inductives_ClassRecKit_2 CL3_Model_Inductives_ClassRecKit_3
  CL3_Model_Inductives_ClassRecKit_4 CL3_Model_Inductives_ClassRecKit_5 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_ClassGenStep_1
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.underTowerOk_of_spines  Model_Inductives_GenClsRhs.lean:282 *)
Theorem CL_Model_underTowerOk_of_spines:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(b:CL_Term_Term) (TT:CL_Term_Term) (ds:CL_Term_Term list) (sigma:num -> 'V).
       (!(k:num).
          k < LENGTH ds ==>
          (!(zs:'V list).
             CL_Semantics_SpineFit L sigma (TAKE k ds) zs ==>
             CL_Semantics_WellDenoted L (CL_Semantics_consList zs sigma)
               (CL_List_getD ds k CL_Term_instInhabitedTerm) /\
             CL_SetTheory_IsTy L
               (CL_Semantics_interp L (CL_Semantics_consList zs sigma)
                  (CL_List_getD ds k CL_Term_instInhabitedTerm)))) ==>
       (!(zs:'V list).
          CL_Semantics_SpineFit L sigma ds zs ==>
          CL_Semantics_WellDenoted L (CL_Semantics_consList zs sigma) b /\
          L.Mem (CL_Semantics_interp L (CL_Semantics_consList zs sigma) b)
            (CL_Semantics_interp L (CL_Semantics_consList zs sigma) TT) /\
          CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_consList zs sigma) TT)) ==>
       CL_Semantics_UnderTowerOk L sigma b TT ds)
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> qid_spec_tac `sigma` >>
  Induct_on `ds`
  >- (gen_tac >> disch_tac >> disch_then (qspec_then `[]` mp_tac) >>
      simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def,
            CL_Semantics_UnderTowerOk_def])
  >> rpt gen_tac >> rename1 `d::ds` >> disch_tac >> disch_tac
  >> pure_rewrite_tac [CL_Semantics_UnderTowerOk_def]
  >> `CL_Semantics_WellDenoted L sigma d /\
      CL_SetTheory_IsTy L (CL_Semantics_interp L sigma d)` by
     (qpat_x_assum `!k. k < LENGTH (d::ds) ==> _` (qspec_then `0` mp_tac) >>
      simp [TAKE_def] >> disch_then (qspec_then `[]` mp_tac) >>
      simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def,
            CL_List_getD_def, oEL_def, CL_Option_getD_def])
  >> asm_rewrite_tac [] >> gen_tac >> disch_tac
  >> first_x_assum (qspec_then `CL_Semantics_cons a sigma`
       (match_mp_tac o REWRITE_RULE [AND_IMP_INTRO]))
  >> conj_tac
  >- (rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
      qpat_x_assum `!k. k < LENGTH (d::ds) ==> _` (qspec_then `SUC k` mp_tac) >>
      simp [TAKE_def] >> disch_then (qspec_then `a::zs` mp_tac) >>
      simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def,
            CL_List_getD_def, oEL_def])
  >> gen_tac >> disch_tac
  >> qpat_x_assum `!zs. CL_Semantics_SpineFit L sigma (d::ds) zs ==> _`
       (qspec_then `a::zs` mp_tac)
  >> simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def]
QED

(* Lean: ConLeche.Model.genIhDomAV_below  Model_Inductives_GenClsRhs.lean:308 *)
Theorem CL_Model_genIhDomAV_below:
  !(D:num) (mt:num) (q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))).
    CL_Model_IhDatumBelow D q ==> mt < D ==> CL_Term_Term_bvarsBelow D (CL_Model_genIhDomAV D mt q)
Proof
  pure_rewrite_tac [CL_Model_IhDatumBelow_def, CL_Model_genIhDomAV_def] >>
  rpt strip_tac >>
  irule CL_Semantics_mkPisAV_below_of >> asm_rewrite_tac [] >>
  irule CL_Semantics_VExprAux_bvarsBelow_mkAppN >> asm_rewrite_tac [] >>
  simp [CL_Term_Term_bvarsBelow_def] >> decide_tac
QED
