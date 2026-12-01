Theory CL3_Semantics_Tower_BlockTower_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CLT_Term_Syntax CLT_Semantics_WellDenoted CL_Semantics_WellDenoted_1 CLT_SetTheory_Core
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_TypeU CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2
  CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3
  CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6
  CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9
  CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12
  CL3_Semantics_Tower_BlockTower_13
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.holeTau_wellDenoted  Semantics_Tower_BlockTower.lean:1247 *)
Theorem CL_Semantics_holeTau_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (H:num -> CL_Term_Term) (sigma:num -> 'V).
       (!(m:num). m < k ==> CL_Semantics_WellDenoted L sigma (H m)) ==>
       (!(ass:'V list) (j:num).
          CL_Semantics_WellDenoted L (CL_Semantics_shiftE (LENGTH ass) 0 (CL_Semantics_consList ass sigma))
            (CL_Semantics_holeTau k H j)))
Proof
  rw [CL_Semantics_shiftE_consList, CL_Semantics_holeTau_def] >>
  IF_CASES_TAC >> simp [CL_Semantics_WellDenoted_def] >>
  first_x_assum irule >> decide_tac
QED

(* Lean: ConLeche.Semantics.FieldsOkB_holeEntsAV  Semantics_Tower_BlockTower.lean:1258 *)
Theorem CL_Semantics_FieldsOkB_holeEntsAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (H:num -> CL_Term_Term) (sigma:num -> 'V).
       (!(m:num). m < k ==> CL_Semantics_WellDenoted L sigma (H m)) ==>
       (!(Fs:CL_Term_Term list) (ass:'V list).
          CL_Semantics_FieldsOkB L w (CL_Semantics_consList ass sigma)
            (CL_Semantics_holeEntsAV k H (LENGTH ass) Fs) <=>
            CL_Semantics_FieldsOkB L w
              (CL_Semantics_consList ass (CL_Semantics_substE L (CL_Semantics_holeTau k H) 0 sigma))
              Fs))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  Induct_on `Fs` >> simp [CL_Semantics_holeEntsAV_def, CL_Semantics_FieldsOkB_def] >>
  rpt gen_tac >>
  `!j. CL_Semantics_WellDenoted L
         (CL_Semantics_shiftE (LENGTH ass) 0 (CL_Semantics_consList ass sigma))
         (CL_Semantics_holeTau k H j)` by
    (irule CL_Semantics_holeTau_wellDenoted >> simp []) >>
  `CL_Semantics_substE L (CL_Semantics_holeTau k H) (LENGTH ass)
      (CL_Semantics_consList ass sigma) =
   CL_Semantics_consList ass (CL_Semantics_substE L (CL_Semantics_holeTau k H) 0 sigma)` by
    (drule CL_Semantics_substE_consList >>
     disch_then (qspecl_then [`CL_Semantics_holeTau k H`, `ass`, `0`, `sigma`] mp_tac) >> simp []) >>
  `!a. CL_Semantics_FieldsOkB L w (CL_Semantics_cons a (CL_Semantics_consList ass sigma))
          (CL_Semantics_holeEntsAV k H (LENGTH ass + 1) Fs) <=>
        CL_Semantics_FieldsOkB L w
          (CL_Semantics_cons a (CL_Semantics_consList ass
            (CL_Semantics_substE L (CL_Semantics_holeTau k H) 0 sigma))) Fs` by
    (gen_tac >>
     qpat_x_assum `!bs. CL_Semantics_FieldsOkB _ _ _ _ <=> _`
       (qspec_then `ass ++ [a]` mp_tac) >>
     simp [LENGTH_APPEND, CL_Semantics_consList_append, CL_Semantics_consList_def]) >>
  simp [CL_Semantics_WellDenoted_substAV, CL_Semantics_interp_substAV]
QED
