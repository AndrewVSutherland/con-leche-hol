Theory CL3_Model_Inductives_FixKit_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT_SetModel_TupleTower CLT_Term_Syntax CLT_Verify_Denote CLT_SetTheory_Derive_Pt CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CL_Semantics_Sat_1 CLT_Semantics_WellDenoted CLT_Semantics_Sat
  CL_Semantics_BasisOk_1 CLT_SetTheory_Core CL_SetModel_TupleTower_1 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_StructEntryKit_1
  CL3_Model_Inductives_StructEntryKit_2 CL3_Model_Inductives_StructEntryKit_3
  CL3_Model_Inductives_StructEntryKit_4 CL3_Model_Inductives_StructEntryKit_5
  CL3_Model_Inductives_StructEntryKit_6 CL3_Model_Inductives_StructEntryKit_7
  CL3_Model_Inductives_StructEntryKit_8 CL3_Model_Inductives_StructEntryKit_9 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3
  CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7
  CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_SetModel_TaggedSum_1
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2 CL3_Model_Inductives_FixKit_3
  CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6 CL3_Model_Inductives_FixKit_7
  CL3_Model_Inductives_FixKit_8 CL3_Model_Inductives_FixKit_9 CL3_Model_Inductives_FixKit_10
  CL3_Model_Inductives_FixKit_11 CL3_Model_Inductives_FixKit_12 CL3_Model_Inductives_FixKit_13
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.fixEntryIotaCore  Model_Inductives_FixKit.lean:980 *)
Theorem CL_Model_fixEntryIotaCore:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (nP:num) (nF:num) (i:num) (ds:CL_Term_Term list) (rho:num -> 'V).
       w <> 0 ==>
       LENGTH ds = nP + nF ==>
       i < nF ==>
       (!(rho1:num -> 'V).
          CL_Semantics_Sat L (REVERSE (TAKE nP ds)) rho1 ==> CL_Semantics_FieldsOkB L w rho1 (DROP nP ds)) ==>
       (!(ys:CL_Term_Term list).
          LENGTH ys = nP + nF ==>
          CL_Semantics_SpineFit L rho ds (MAP (CL_Semantics_interp L rho) ys) ==>
          CL_Semantics_interp L rho
            (CL_Verify_projNV (i + 1)
               (CL_Term_Term_mkAppN
                  (CL_Semantics_sumMkAV w 0 ds (DROP nP ds) (CL_Semantics_uChains [DROP nP ds]))
                  ys)) =
            CL_Semantics_interp L rho (CL_List_getD ys (nP + i) CL_Term_instInhabitedTerm)))
Proof
  rpt strip_tac >>
  ‘nP <= LENGTH ds’ by decide_tac >>
  ‘CL_Semantics_SpineFit L rho (TAKE nP ds ++ DROP nP ds)
     (MAP (CL_Semantics_interp L rho) ys)’ by simp [] >>
  qpat_assum ‘CL_SetTheory L’ (fn th =>
    drule (MATCH_MP CL_Semantics_spineFit_append_inv th)) >>
  disch_then (qx_choose_then ‘as1’ (qx_choose_then ‘bs’ strip_assume_tac)) >>
  ‘LENGTH as1 = nP’ by
    (qpat_assum ‘CL_Semantics_SpineFit L rho (TAKE nP ds) as1’
       (fn fit => qpat_assum ‘CL_SetTheory L’ (fn th =>
          mp_tac (MATCH_MP (MATCH_MP CL_Semantics_SpineFit_length_eq th) fit))) >>
     simp [LENGTH_TAKE]) >>
  ‘LENGTH bs = nF’ by
    (qpat_assum ‘CL_Semantics_SpineFit L (CL_Semantics_consList as1 rho) _ _’
       (fn fit => qpat_assum ‘CL_SetTheory L’ (fn th =>
          mp_tac (MATCH_MP (MATCH_MP CL_Semantics_SpineFit_length_eq th) fit))) >>
     simp [LENGTH_DROP]) >>
  ‘CL_Semantics_Sat L (REVERSE (TAKE nP ds)) (CL_Semantics_consList as1 rho)’ by
    (qpat_assum ‘CL_SetTheory L’ (fn th =>
       mp_tac (Q.SPECL [‘TAKE nP ds’, ‘as1’, ‘[]’, ‘rho’]
         (MATCH_MP CL_Model_sat_of_spineFit th))) >>
     simp [CL_Semantics_Sat_nil]) >>
  ‘CL_Semantics_SumFieldsOkB L w (CL_Semantics_consList as1 rho)
     (CL_Semantics_uChains [DROP nP ds])’ by
    (irule CL_Semantics_SumFieldsOkB_uChains >>
     simp [CL_Semantics_SumFieldsOkB_def]) >>
  ‘FOLDL (CL_SetTheory_app L)
      (CL_Semantics_interp L rho
        (CL_Semantics_sumMkAV w 0 ds (DROP nP ds) (CL_Semantics_uChains [DROP nP ds])))
      (as1 ++ bs) =
    CL_SetTheory_Tower_inj L 0 (CL_SetTheory_Tower_mkTower L (bs ++ [CL_SetTheory_pt L]))’ by
    (qpat_assum ‘CL_SetTheory L’ (fn th =>
       qpat_assum ‘w <> 0’ (fn hw =>
         mp_tac (Q.SPECL [‘TAKE nP ds’, ‘DROP nP ds’, ‘CL_Semantics_uChains [DROP nP ds]’,
                         ‘rho’, ‘as1’, ‘bs’]
           (MATCH_MP (Q.SPECL [‘w’, ‘0’] (MATCH_MP CL_Semantics_sumMkAV_fold th)) hw)))) >>
     simp [CL_Semantics_uChains_getElemQ, oEL_def]) >>
  simp [CL_Semantics_projNV_interp, CL_Model_interp_mkAppN_foldl,
        CL_Model_projS_succ_inj, CL_SetTheory_Tower_projS_mkTower_getD] >>
  ‘nP + i < LENGTH ys’ by decide_tac >>
  ‘~(nP + i < nP)’ by decide_tac >>
  simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def] >>
  qpat_x_assum ‘MAP (CL_Semantics_interp L rho) ys = as1 ++ bs’
    (mp_tac o AP_TERM “EL (nP + i) : 'V list -> 'V”) >>
  simp [EL_MAP, EL_APPEND_EQN]
QED

(* Lean: ConLeche.Model.fixEntryIotaZeroPt  Model_Inductives_FixKit.lean:1017 *)
Theorem CL_Model_fixEntryIotaZeroPt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nP:num) (i:num) (ds:CL_Term_Term list) (rho:num -> 'V) (ys:CL_Term_Term list).
       CL_Semantics_interp L rho
         (CL_Verify_projNV (i + 1)
            (CL_Term_Term_mkAppN
               (CL_Semantics_sumMkAV 0 0 ds (DROP nP ds) (CL_Semantics_uChains [DROP nP ds]))
               ys)) =
         CL_SetTheory_pt L)
Proof
  rpt strip_tac >>
  simp [CL_Semantics_projNV_interp, CL_Model_interp_mkAppN_foldl,
        CL_Semantics_sumMkAV_zero, CL_Semantics_foldl_app_pt', CL_SetTheory_Tower_projS_pt]
QED
