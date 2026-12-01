Theory CL3_Semantics_Tower_TowerKit_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetModel_Value CLT_SetTheory_Core CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_TypeU
  CLT_SetTheory_Derive_Univ CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted CL_SetModel_Ops_2
  CLT_SetModel_Ops CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3
  CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7
  CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_SetTheory_Derive_Univ_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.IsTy_sqBody  Semantics_Tower_TowerKit.lean:396 *)
Theorem CL_Semantics_IsTy_sqBody:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (rho:num -> 'V).
       CL_SetTheory_IsTy L (CL_Semantics_interp L rho (CL_Semantics_sqBodyAV Fs)))
Proof
  simp [CL_Semantics_sqBodyAV_interp, CL_SetTheory_IsTy_def,
        CL_Semantics_towerSet_zero_univZero_teleOfFields]
QED

(* Lean: ConLeche.Semantics.sqBodyAV_wellDenoted  Semantics_Tower_TowerKit.lean:402 *)
Theorem CL_Semantics_sqBodyAV_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_FieldsOkB L 0 rho Fs ==> CL_Semantics_WellDenoted L rho (CL_Semantics_sqBodyAV Fs))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `Fs`
  >- simp [CL_Semantics_sqBodyAV_def, CL_Semantics_WellDenoted_const] >>
  simp [CL_Semantics_sqBodyAV_def, CL_Semantics_negAV_def,
        CL_Semantics_FieldsOkB_def, CL_Semantics_WellDenoted_pi,
        CL_Semantics_WellDenoted_const, CL_Semantics_IsTy_sqBody,
        CL_Semantics_interp_def, CL_SetModel_piV_def, CL_SetModel_IsTy_piR,
        CL_SetModel_bval_def, CL_SetTheory_IsTy_empty] >>
  metis_tac []
QED
