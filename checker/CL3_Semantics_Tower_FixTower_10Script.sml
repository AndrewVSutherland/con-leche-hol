Theory CL3_Semantics_Tower_FixTower_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Verify_Denote_VClosed CLT_Semantics_Tower_TowerKit CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.mkPisAV_below_of  Semantics_Tower_FixTower.lean:443 *)
Theorem CL_Semantics_mkPisAV_below_of:
  !(CC:CL_Term_Term) (ds:CL_Term_Term list) (k:num).
    CL_Semantics_DomsBelow k ds ==>
    CL_Term_Term_bvarsBelow (k + LENGTH ds) CC ==>
    CL_Term_Term_bvarsBelow k (CL_Semantics_mkPisAV ds CC)
Proof
  gen_tac >> Induct_on `ds` >>
  simp [CL_Semantics_DomsBelow_def, CL_Semantics_mkPisAV_def,
        CL_Term_Term_bvarsBelow_def, ADD1] >>
  rpt strip_tac >> first_x_assum irule >>
  gvs [AC ADD_ASSOC ADD_COMM]
QED
