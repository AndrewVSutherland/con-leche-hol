Theory CL3_Semantics_Tower_TowerKit_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_WellDenoted CLT_SetTheory_Core CL_Semantics_WellDenoted_1 CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_TypeU CLT_SetModel_TupleTower CL3_SetModel_TupleTower_1
  CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5
  CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.mkTowerGo_wellDenoted  Semantics_Tower_TowerKit.lean:1199 *)
Theorem CL_Semantics_mkTowerGo_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Fs:CL_Term_Term list) (rhop:num -> 'V) (bs:'V list).
       CL_Semantics_FieldsOkB L w rhop Fs ==>
       CL_Semantics_SpineFit L rhop Fs bs ==>
       CL_Semantics_WellDenoted L (CL_Semantics_consList bs rhop) (CL_Semantics_mkTowerGo w Fs))
Proof
  gen_tac >> strip_tac >> gen_tac >> Cases_on `w = 0`
  >- simp [CL_Semantics_mkTowerGo_zero, CL_Semantics_WellDenoted_def]
  >> asm_simp_tac std_ss [CL_Semantics_mkTowerGo_pos]
  >> metis_tac [CL_Semantics_mkTowerGoPos_wellDenoted]
QED

(* Lean: ConLeche.Semantics.FieldsOkB.drop  Semantics_Tower_TowerKit.lean:1209 *)
Theorem CL_Semantics_FieldsOkB_drop:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Fs1:CL_Term_Term list) (ass:'V list) (Fs2:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_FieldsOkB L w rho (Fs1 ++ Fs2) ==>
       CL_Semantics_SpineFit L rho Fs1 ass ==>
       CL_Semantics_FieldsOkB L w (CL_Semantics_consList ass rho) Fs2)
Proof
  gen_tac >> disch_tac >> gen_tac >> Induct_on `Fs1`
  >> rpt gen_tac >> Cases_on `ass`
  >> simp [CL_Semantics_consList_def, CL_Semantics_SpineFit_def,
           CL_Semantics_FieldsOkB_def]
  >> metis_tac []
QED

(* Lean: ConLeche.Semantics.projList_eq_map_range  Semantics_Tower_TowerKit.lean:1235 *)
Theorem CL_Semantics_projList_eq_map_range:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (x:'V).
       CL_SetTheory_Tower_projList L n x = MAP (\(i:num). CL_SetTheory_Tower_projS L i x) (COUNT_LIST n))
Proof
  gen_tac >> strip_tac
  >> drule_then assume_tac CL_SetTheory_Tower_projList_length
  >> drule_then assume_tac CL_SetTheory_Tower_projList_get
  >> simp [LIST_EQ_REWRITE, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST]
QED
