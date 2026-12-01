Theory CL3_Model_Inductives_FixKit_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Core CLT_SetTheory_Derive_Omega CLT_SetModel_TupleTower CLT_Term_Syntax
  CLT_Semantics_WellDenoted CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3
  CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7
  CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2
  CL3_SetModel_TaggedSum_1 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2 CL3_Model_Inductives_FixKit_3
  CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.dropS_one_inj  Model_Inductives_FixKit.lean:730 *)
Theorem CL_Model_dropS_one_inj:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(j:num) (a:'V). CL_SetTheory_Tower_dropS L 1 (CL_SetTheory_Tower_inj L j a) = a)
Proof
  rpt strip_tac >>
  ONCE_REWRITE_TAC [ONE] >>
  simp [CL_SetTheory_Tower_dropS_def,
        CL_SetTheory_Tower_inj_def, CL_SetTheory_ssnd_spair]
QED

(* Lean: ConLeche.Model.projS_succ_inj  Model_Inductives_FixKit.lean:735 *)
Theorem CL_Model_projS_succ_inj:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(i:num) (j:num) (a:'V).
       CL_SetTheory_Tower_projS L (i + 1) (CL_SetTheory_Tower_inj L j a) = CL_SetTheory_Tower_projS L i a)
Proof
  rpt strip_tac >>
  simp [Once CL_SetTheory_Tower_projS_add_dropS, CL_Model_dropS_one_inj]
QED

(* Lean: ConLeche.Model.fieldsBound_append_idxEq  Model_Inductives_FixKit.lean:739 *)
Theorem CL_Model_fieldsBound_append_idxEq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (rho':num -> 'V) (Fs:CL_Term_Term list).
       w <> 0 ==>
       CL_Semantics_FieldsOkB L w rho' Fs ==>
       CL_Semantics_FieldsBound L w rho' (Fs ++ [CL_Semantics_idxEqAV []]))
Proof
  rpt strip_tac >>
  irule CL_Semantics_FieldsOkB_toBound >>
  simp [] >>
  irule CL_Semantics_FieldsOkB_append_idxEq >>
  simp [CL_Semantics_EqsOk_def]
QED
