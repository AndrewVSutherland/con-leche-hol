Theory CL3_Semantics_Tower_SumTower_19
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Term_Subst CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.mkTowerGoUPos  Semantics_Tower_SumTower.lean:1395 *)
Definition CL_Semantics_mkTowerGoUPos_def:
  (CL_Semantics_mkTowerGoUPos : num -> CL_Term_Term -> CL_Term_Term list -> CL_Term_Term) (w:num)
    (E:CL_Term_Term)
    [] =
    CL_Term_Term_app
      (CL_Term_Term_app
         (CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_const CL_Term_BConst_psigmaMk [w; w]) E)
            (CL_Term_Term_lam E (CL_Term_Term_const CL_Term_BConst_punit [w])))
         CL_Term_Term_prf)
      (CL_Term_Term_const CL_Term_BConst_punitUnit [w]) /\
  (CL_Semantics_mkTowerGoUPos : num -> CL_Term_Term -> CL_Term_Term list -> CL_Term_Term) (w:num)
    (E:CL_Term_Term)
    ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list)) =
    CL_Term_Term_app
      (CL_Term_Term_app
         (CL_Term_Term_app
            (CL_Term_Term_app (CL_Term_Term_const CL_Term_BConst_psigmaMk [w; w])
               (CL_Term_Term_liftN (LENGTH Fs + 1) FF 0))
            (CL_Term_Term_lam (CL_Term_Term_liftN (LENGTH Fs + 1) FF 0)
               (CL_Term_Term_liftN (LENGTH Fs + 1) (CL_Semantics_towerBodyAV w (Fs ++ [E])) 1)))
         (CL_Term_Term_bvar (LENGTH Fs)))
      (CL_Semantics_mkTowerGoUPos w E Fs)
End

(* Lean: ConLeche.Semantics.mkTowerGoU  Semantics_Tower_SumTower.lean:1409 *)
Definition CL_Semantics_mkTowerGoU_def:
  (CL_Semantics_mkTowerGoU : num -> CL_Term_Term list -> CL_Term_Term -> CL_Term_Term) (w:num)
    (Fs:CL_Term_Term list)
    (E:CL_Term_Term) =
    if w = 0 then CL_Term_Term_const CL_Term_BConst_punitUnit [] else CL_Semantics_mkTowerGoUPos w E Fs
End

(* Lean: ConLeche.Semantics.mkTowerGoU_zero  Semantics_Tower_SumTower.lean:1413 *)
Theorem CL_Semantics_mkTowerGoU_zero:
  !(Fs:CL_Term_Term list) (E:CL_Term_Term).
    CL_Semantics_mkTowerGoU 0 Fs E = CL_Term_Term_const CL_Term_BConst_punitUnit []
Proof
  simp [CL_Semantics_mkTowerGoU_def]
QED

(* Lean: ConLeche.Semantics.mkTowerGoU_pos  Semantics_Tower_SumTower.lean:1416 *)
Theorem CL_Semantics_mkTowerGoU_pos:
  !(w:num).
    w <> 0 ==>
    (!(Fs:CL_Term_Term list) (E:CL_Term_Term).
       CL_Semantics_mkTowerGoU w Fs E = CL_Semantics_mkTowerGoUPos w E Fs)
Proof
  simp [CL_Semantics_mkTowerGoU_def]
QED
