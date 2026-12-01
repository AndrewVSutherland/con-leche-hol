Theory CL3_Semantics_Tower_BlockTower_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Const CLT_Prelude
  CLT_Term_Syntax CLT_Term_Subst CLT_Verify_Denote CLT_Semantics_Tower_TowerKit CL3_SetModel_Value_1
  CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_Semantics_Tower_SumTower_1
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
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_BasisType_1 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.blockUs  Semantics_Tower_BlockTower.lean:254 *)
Definition CL_Semantics_blockUs_def:
  (CL_Semantics_blockUs : num -> num -> (num -> num) -> num list) (k:num) (w:num) (uf:num -> num) =
    MAP uf (COUNT_LIST k) ++ [w]
End

(* Lean: ConLeche.Semantics.blockUs_lt  Semantics_Tower_BlockTower.lean:258 *)
Theorem CL_Semantics_blockUs_lt:
  !(k:num) (w:num) (uf:num -> num) (m:num). m < k ==> CL_Term_lv (CL_Semantics_blockUs k w uf) m = uf m
Proof
  rpt strip_tac >>
  simp [CL_Semantics_blockUs_def, CL_Term_lv_def, CL_List_getD_def,
        oEL_THM, CL_Option_getD_def, LENGTH_COUNT_LIST, EL_APPEND1,
        EL_MAP, EL_COUNT_LIST, DECIDE ``!m k:num. m < k ==> m < k + 1``]
QED

(* Lean: ConLeche.Semantics.blockUs_top  Semantics_Tower_BlockTower.lean:265 *)
Theorem CL_Semantics_blockUs_top:
  !(k:num) (w:num) (uf:num -> num). CL_Term_lv (CL_Semantics_blockUs k w uf) k = w
Proof
  simp [CL_Semantics_blockUs_def, CL_Term_lv_def, CL_List_getD_def,
        oEL_THM, CL_Option_getD_def, LENGTH_COUNT_LIST, EL_APPEND2]
QED

(* Lean: ConLeche.Semantics.blockR  Semantics_Tower_BlockTower.lean:270 *)
Definition CL_Semantics_blockR_def:
  (CL_Semantics_blockR : num -> num -> (num -> num) -> num) (k:num) (w:num) (uf:num -> num) =
    CL_Term_tupleFamSort k (CL_Semantics_blockUs k w uf)
End

(* Lean: ConLeche.Semantics.blockS  Semantics_Tower_BlockTower.lean:274 *)
Definition CL_Semantics_blockS_def:
  (CL_Semantics_blockS : num -> num -> (num -> num) -> num) (k:num) (w:num) (uf:num -> num) =
    CL_Term_tupleIdxSort (CL_Semantics_blockUs k w uf)
End

(* Lean: ConLeche.Semantics.blockR_ne_zero  Semantics_Tower_BlockTower.lean:277 *)
Theorem CL_Semantics_blockR_ne_zero:
  !(k:num) (w:num) (uf:num -> num). CL_Semantics_blockR k w uf <> 0
Proof
  simp [CL_Semantics_blockR_def, CL_Term_tupleFamSort_def]
QED

(* Lean: ConLeche.Semantics.blockS_ne_zero  Semantics_Tower_BlockTower.lean:280 *)
Theorem CL_Semantics_blockS_ne_zero:
  !(k:num) (w:num) (uf:num -> num). CL_Semantics_blockS k w uf <> 0
Proof
  simp [CL_Semantics_blockS_def, CL_Term_tupleIdxSort_def]
QED

(* Lean: ConLeche.Semantics.blockArmG  Semantics_Tower_BlockTower.lean:285 *)
Definition CL_Semantics_blockArmG_def:
  (CL_Semantics_blockArmG : num -> (num -> num) -> (num -> CL_Term_Term list) -> (num -> CL_Term_Term list list) -> num -> CL_Term_Term)
    (w:num)
    (uf:num -> num)
    (Idss:num -> CL_Term_Term list)
    (Chs:num -> CL_Term_Term list list)
    (m:num) =
    CL_Term_Term_lam (CL_Term_Term_liftN 1 (CL_Semantics_idxTyAV (uf m) (Idss m)) 0)
      (CL_Semantics_sumBodyAV w (Chs m))
End

(* Lean: ConLeche.Semantics.famsTyBAV  Semantics_Tower_BlockTower.lean:293 *)
Definition CL_Semantics_famsTyBAV_def:
  (CL_Semantics_famsTyBAV : num -> num -> (num -> num) -> (num -> CL_Term_Term list) -> CL_Term_Term)
    (k:num)
    (w:num)
    (uf:num -> num)
    (Idss:num -> CL_Term_Term list) =
    CL_Semantics_ndTowerAV (CL_Semantics_blockR k w uf) (\(m:num). CL_Semantics_famTyAV (uf m) w (Idss m)) 0
      0
      k
End

(* Lean: ConLeche.Semantics.idxTupAV  Semantics_Tower_BlockTower.lean:298 *)
Definition CL_Semantics_idxTupAV_def:
  (CL_Semantics_idxTupAV : num -> num -> (num -> num) -> (num -> CL_Term_Term list) -> CL_Term_Term) (k:num)
    (w:num)
    (uf:num -> num)
    (Idss:num -> CL_Term_Term list) =
    CL_Semantics_ndMkTowerAV (CL_Semantics_blockS k w uf) (\(m:num). CL_Term_Term_sort (uf m))
      (\(m:num). CL_Semantics_idxTyAV (uf m) (Idss m))
      0
      k
End

(* Lean: ConLeche.Semantics.blockFunG  Semantics_Tower_BlockTower.lean:302 *)
Definition CL_Semantics_blockFunG_def:
  (CL_Semantics_blockFunG : num -> num -> (num -> num) -> (num -> CL_Term_Term list) -> (num -> CL_Term_Term list list) -> CL_Term_Term)
    (k:num)
    (w:num)
    (uf:num -> num)
    (Idss:num -> CL_Term_Term list)
    (Chs:num -> CL_Term_Term list list) =
    CL_Term_Term_lam (CL_Semantics_famsTyBAV k w uf Idss)
      (CL_Semantics_ndMkTowerAV (CL_Semantics_blockR k w uf)
         (\(m:num). CL_Term_Term_liftN 1 (CL_Semantics_famTyAV (uf m) w (Idss m)) 0)
         (\(m:num). CL_Semantics_blockArmG w uf Idss Chs m)
         0
         k)
End

(* Lean: ConLeche.Semantics.blockBodyG  Semantics_Tower_BlockTower.lean:311 *)
Definition CL_Semantics_blockBodyG_def:
  (CL_Semantics_blockBodyG : num -> num -> (num -> num) -> (num -> CL_Term_Term list) -> (num -> CL_Term_Term list list) -> CL_Term_Term)
    (k:num)
    (w:num)
    (uf:num -> num)
    (Idss:num -> CL_Term_Term list)
    (Chs:num -> CL_Term_Term list list) =
    CL_Term_Term_mkAppN (CL_Term_Term_const (CL_Term_BConst_lfpTuple k) (CL_Semantics_blockUs k w uf))
      [CL_Semantics_idxTupAV k w uf Idss; CL_Semantics_blockFunG k w uf Idss Chs]
End

(* Lean: ConLeche.Semantics.blockTyG  Semantics_Tower_BlockTower.lean:319 *)
Definition CL_Semantics_blockTyG_def:
  (CL_Semantics_blockTyG : num -> num -> (num -> num) -> (num -> CL_Term_Term list) -> (num -> CL_Term_Term list list) -> CL_Term_Term list -> num -> CL_Term_Term)
    (k:num)
    (w:num)
    (uf:num -> num)
    (Idss:num -> CL_Term_Term list)
    (Chs:num -> CL_Term_Term list list)
    (pps:CL_Term_Term list)
    (m:num) =
    CL_Semantics_mkLamsAV pps
      (CL_Term_Term_app
         (CL_Verify_projNV m
            (CL_Term_Term_liftN (LENGTH (Idss m)) (CL_Semantics_blockBodyG k w uf Idss Chs) 0))
         (CL_Semantics_mkTowerGo (uf m) (Idss m)))
End
