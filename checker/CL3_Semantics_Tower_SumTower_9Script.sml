Theory CL3_Semantics_Tower_SumTower_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Omega CLT_SetTheory_Derive_Univ CLT_SetTheory_Core CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetTheory_Derive_Univ_1 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.sumBodyAVPos  Semantics_Tower_SumTower.lean:640 *)
Definition CL_Semantics_sumBodyAVPos_def:
  (CL_Semantics_sumBodyAVPos : num -> CL_Term_Term list list -> CL_Term_Term) (w:num)
    (Fss:CL_Term_Term list list) =
    CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_const CL_Term_BConst_psigma [w; w]) CL_Semantics_natAV)
      (CL_Term_Term_lam CL_Semantics_natAV
         (CL_Semantics_caseAVAt w (MAP (CL_Semantics_towerBodyAV w) Fss) 1 (CL_Term_Term_bvar 0)))
End

(* Lean: ConLeche.Semantics.sqSumBodyAV  Semantics_Tower_SumTower.lean:645 *)
Definition CL_Semantics_sqSumBodyAV_def:
  (CL_Semantics_sqSumBodyAV : CL_Term_Term list list -> CL_Term_Term) (Fss:CL_Term_Term list list) =
    CL_Semantics_negAV
      (CL_Term_Term_pi CL_Semantics_natAV
         (CL_Semantics_negAV
            (CL_Semantics_caseAVAt 0 (MAP (CL_Semantics_towerBodyAV 0) Fss) 1 (CL_Term_Term_bvar 0))))
End

(* Lean: ConLeche.Semantics.sumBodyAV  Semantics_Tower_SumTower.lean:649 *)
Definition CL_Semantics_sumBodyAV_def:
  (CL_Semantics_sumBodyAV : num -> CL_Term_Term list list -> CL_Term_Term) (w:num)
    (Fss:CL_Term_Term list list) =
    if w = 0 then CL_Semantics_sqSumBodyAV Fss else CL_Semantics_sumBodyAVPos w Fss
End

(* Lean: ConLeche.Semantics.sumBodyAV_zero  Semantics_Tower_SumTower.lean:653 *)
Theorem CL_Semantics_sumBodyAV_zero:
  !(Fss:CL_Term_Term list list). CL_Semantics_sumBodyAV 0 Fss = CL_Semantics_sqSumBodyAV Fss
Proof
  simp [CL_Semantics_sumBodyAV_def]
QED

(* Lean: ConLeche.Semantics.sumBodyAV_pos  Semantics_Tower_SumTower.lean:655 *)
Theorem CL_Semantics_sumBodyAV_pos:
  !(w:num).
    w <> 0 ==>
    (!(Fss:CL_Term_Term list list). CL_Semantics_sumBodyAV w Fss = CL_Semantics_sumBodyAVPos w Fss)
Proof
  simp [CL_Semantics_sumBodyAV_def]
QED

(* Lean: ConLeche.Semantics.omega_mem_univ_pos  Semantics_Tower_SumTower.lean:658 *)
Theorem CL_Semantics_omega_mem_univ_pos:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(w:num). w <> 0 ==> L.Mem (CL_SetTheory_omega L) (CL_SetTheory_univ L w))
Proof
  gen_tac >> disch_tac >> gen_tac >> Cases_on `w` >>
  simp [ADD1] >> metis_tac [CL_SetTheory_omega_mem_univ_succ]
QED
