Theory CL3_Semantics_Tower_BlockTower_16
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted CL_Semantics_WellDenoted_1
  CLT_SetTheory_Core CLT_SetTheory_Derive_TypeU CLT_Semantics_Tower_TowerKit CL_Semantics_Interp_1
  CLT_Term_Subst CL_Semantics_Kit_1 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2 CL3_Semantics_Tower_BlockTower_3
  CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5 CL3_Semantics_Tower_BlockTower_6
  CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8 CL3_Semantics_Tower_BlockTower_9
  CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11 CL3_Semantics_Tower_BlockTower_12
  CL3_Semantics_Tower_BlockTower_13 CL3_Semantics_Tower_BlockTower_14 CL3_Semantics_Tower_BlockTower_15
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.mkLamsAV_one_wellDenoted  Semantics_Tower_BlockTower.lean:1306 *)
Theorem CL_Semantics_mkLamsAV_one_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(b:CL_Term_Term) (Ts:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_FieldsOkB L 0 rho Ts ==>
       (!(vs:'V list).
          CL_Semantics_SpineFit L rho Ts vs ==> CL_Semantics_WellDenoted L (CL_Semantics_consList vs rho) b) ==>
       CL_Semantics_WellDenoted L rho (CL_Semantics_mkLamsAV Ts b))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  Induct_on `Ts` >-
    (simp [CL_Semantics_FieldsOkB_def, CL_Semantics_mkLamsAV_def] >>
     rpt strip_tac >> first_x_assum (qspec_then `[]` mp_tac) >>
     simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def]) >>
  simp [CL_Semantics_FieldsOkB_def, CL_Semantics_mkLamsAV_def,
        CL_Semantics_WellDenoted_lam] >>
  rpt strip_tac >> first_x_assum (qspec_then `CL_Semantics_cons x rho` mp_tac) >>
  impl_tac >- metis_tac [] >>
  disch_then irule >> rpt strip_tac >>
  qpat_x_assum `!vs. _` (qspec_then `x :: vs` mp_tac) >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def]
QED

(* Lean: ConLeche.Semantics.FieldsOkB_zero_of  Semantics_Tower_BlockTower.lean:1319 *)
Theorem CL_Semantics_FieldsOkB_zero_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Ts:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_FieldsOkB L w rho Ts ==> CL_Semantics_FieldsOkB L 0 rho Ts)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  Induct_on `Ts` >> simp [CL_Semantics_FieldsOkB_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.fieldsBound_liftFields  Semantics_Tower_BlockTower.lean:1325 *)
Theorem CL_Semantics_fieldsBound_liftFields:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (n:num) (Fs:CL_Term_Term list) (k:num) (sigma:num -> 'V).
       CL_Semantics_FieldsBound L w sigma (CL_Semantics_liftFields n k Fs) <=>
         CL_Semantics_FieldsBound L w (CL_Semantics_shiftE n k sigma) Fs)
Proof
  rpt gen_tac >> strip_tac >> ntac 2 gen_tac >>
  Induct_on `Fs` >>
  rpt strip_tac >>
  simp [CL_Semantics_liftFields_def, CL_Semantics_FieldsBound_def,
        CL_Semantics_interp_liftN, CL_Semantics_cons_shiftE]
QED
