Theory CL3_Semantics_Tower_FixTower_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit
  CLT_Semantics_WellDenoted CLT_SetModel_TupleTower CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_TypeU CLT_Term_Syntax CLT_Verify_Denote_VClosed
  CL_Semantics_Interp_1 CLT_SetModel_Value CLT_SetTheory_Derive_Univ CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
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
  CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4
  CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8
  CL3_SetModel_TupleTower_9 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.idxTyAV  Semantics_Tower_FixTower.lean:40 *)
Definition CL_Semantics_idxTyAV_def:
  (CL_Semantics_idxTyAV : num -> CL_Term_Term list -> CL_Term_Term) (u:num) (Ids:CL_Term_Term list) =
    CL_Semantics_towerBodyAV u Ids
End

(* Lean: ConLeche.Semantics.IdxOk  Semantics_Tower_FixTower.lean:43 *)
Definition CL_Semantics_IdxOk_def:
  (CL_Semantics_IdxOk : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> CL_Term_Term list -> bool)
    (L:'V CL_SetTheory_ops)
    (u:num)
    (rhop:num -> 'V)
    (Ids:CL_Term_Term list) <=>
    CL_Semantics_FieldsOkB L u rhop Ids /\ CL_Semantics_FieldsBound L u rhop Ids
End
