Theory CL3_Semantics_Tower_SumTower_21
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Prelude CLT_Term_Const CLT_SetModel_Value
  CLT_SetTheory_Core CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Sigma CLT_Semantics_Interp CLT_SetModel_TupleTower
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.mkTowerGoUPos_interp.spineFit_append_inv_mpr  Semantics_Tower_SumTower.lean:1511 *)
Theorem CL_Semantics_mkTowerGoUPos_interp_spineFit_append_inv_mpr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Fs:CL_Term_Term list) (Gs:CL_Term_Term list) (ass:'V list) (bs:'V list).
       CL_Semantics_SpineFit L rho Fs ass ==>
       CL_Semantics_SpineFit L (CL_Semantics_consList ass rho) Gs bs ==>
       CL_Semantics_SpineFit L rho (Fs ++ Gs) (ass ++ bs))
Proof
  metis_tac [CL_Semantics_SpineFit_append]
QED

(* Lean: ConLeche.Semantics.mkTowerGoU_interp  Semantics_Tower_SumTower.lean:1515 *)
Theorem CL_Semantics_mkTowerGoU_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (E:CL_Term_Term) (Fs:CL_Term_Term list) (rhop:num -> 'V) (bs:'V list).
       (w <> 0 ==> CL_Semantics_FieldsBound L w rhop (Fs ++ [E])) ==>
       CL_Semantics_SpineFit L rhop Fs bs ==>
       L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L (CL_Semantics_consList bs rhop) E) ==>
       CL_Semantics_interp L (CL_Semantics_consList bs rhop) (CL_Semantics_mkTowerGoU w Fs E) =
         (if w = 0 then CL_SetTheory_pt L else CL_SetTheory_Tower_mkTower L (bs ++ [CL_SetTheory_pt L])))
Proof
  rpt strip_tac >> Cases_on `w = 0`
  >- fs [CL_Semantics_mkTowerGoU_zero, CL_Semantics_interp_def,
           CL_SetModel_bval_def, CL_SetTheory_unitAt_def, CL_Term_lv_def,
           CL_List_getD_def, CL_Option_getD_def, oEL_def]
  >> fs [CL_Semantics_mkTowerGoU_pos]
  >> irule CL_Semantics_mkTowerGoUPos_interp
  >> fs []
QED
