Theory CL3_Semantics_Tower_TowerKit_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CL_SetModel_Ops_3 CLT_SetModel_Value CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Univ_1 CLT_SetTheory_Derive_Sigma CLT_SetModel_Ops
  CLT_SetTheory_Core CLT_SetTheory_Derive_Pt CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2
  CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6
  CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_SetTheory_Derive_Sigma_1
  CL3_SetTheory_Derive_Sigma_2 CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3
  CL3_SetModel_Value_4 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CLT_Term_Const CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.towerBodyAVPos_interp  Semantics_Tower_TowerKit.lean:418 *)
Theorem CL_Semantics_towerBodyAVPos_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Fs:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_FieldsBound L w rho Fs ==>
       CL_Semantics_interp L rho (CL_Semantics_towerBodyAVPos w Fs) =
         CL_SetTheory_Tower_towerSet L w (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> Induct_on `Fs`
  >- simp [CL_Semantics_towerBodyAVPos_def, CL_Semantics_interp_def,
           CL_SetModel_bval_def, CL_Term_lv_def, CL_List_getD_def,
           CL_Option_getD_def, oEL_THM, CL_Semantics_teleOfFields_def,
           CL_SetTheory_Tower_towerSet_def] >>
  rpt gen_tac >> simp [CL_Semantics_FieldsBound_def] >> strip_tac >>
  `L.Mem (CL_SetModel_lamV L (CL_Semantics_interp L rho h)
     (\x. CL_Semantics_interp L (CL_Semantics_cons x rho)
            (CL_Semantics_towerBodyAVPos w Fs)))
     (CL_SetModel_psigmaFibreSpace L w (CL_Semantics_interp L rho h))` by
    (simp [CL_SetModel_psigmaFibreSpace_def] >>
     irule CL_SetModel_lamV_mem >>
     simp [CL_SetTheory_IsTy_univ] >> rpt strip_tac >>
     `CL_Semantics_FieldsBound L w (CL_Semantics_cons x rho) Fs` by metis_tac [] >>
     simp [] >> metis_tac [CL_Semantics_towerSet_univ_teleOfFields]) >>
  simp [CL_Semantics_towerBodyAVPos_def, CL_Semantics_interp_def,
        CL_SetModel_bval_def, CL_Term_lv_def, CL_List_getD_def,
        CL_Option_getD_def, oEL_THM, CL_Semantics_teleOfFields_def,
        CL_SetTheory_Tower_towerSet_def, CL_SetModel_psigmaV_app, MAX_DEF] >>
  irule CL_SetTheory_sigma_congr >> simp [CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.Semantics.towerBodyAV_interp  Semantics_Tower_TowerKit.lean:451 *)
Theorem CL_Semantics_towerBodyAV_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Fs:CL_Term_Term list) (rho:num -> 'V).
       (w <> 0 ==> CL_Semantics_FieldsBound L w rho Fs) ==>
       CL_Semantics_interp L rho (CL_Semantics_towerBodyAV w Fs) =
         CL_SetTheory_Tower_towerSet L w (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs))
Proof
  rpt strip_tac >> Cases_on `w = 0`
  >- gvs [CL_Semantics_towerBodyAV_zero, CL_Semantics_sqBodyAV_interp] >>
  simp [CL_Semantics_towerBodyAV_pos, CL_Semantics_towerBodyAVPos_interp]
QED

(* Lean: ConLeche.Semantics.towerSet_univ_of_okB  Semantics_Tower_TowerKit.lean:461 *)
Theorem CL_Semantics_towerSet_univ_of_okB:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Fs:CL_Term_Term list) (rho:num -> 'V).
       (w <> 0 ==> CL_Semantics_FieldsBound L w rho Fs) ==>
       L.Mem (CL_SetTheory_Tower_towerSet L w (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs))
         (CL_SetTheory_univ L w))
Proof
  rpt strip_tac >> Cases_on `w = 0`
  >- gvs [CL_SetTheory_univ_zero, CL_Semantics_towerSet_zero_univZero_teleOfFields] >>
  simp [CL_Semantics_towerSet_univ_teleOfFields]
QED
