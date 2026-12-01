Theory CL3_Semantics_Tower_BlockTower_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit
  CLT_Semantics_WellDenoted CLT_SetModel_Ops CLT_SetModel_TupleTower CLT_SetModel_Value CLT_SetTheory_Core
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Univ
  CLT_Term_Const CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CL_Semantics_Interp_1
  CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_TypeU
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Semantics_BasisType_1
  CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TaggedSum_1 CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2
  CL3_Semantics_Tower_BlockTower_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.blockIdx  Semantics_Tower_BlockTower.lean:332 *)
Definition CL_Semantics_blockIdx_def:
  (CL_Semantics_blockIdx : 'V CL_SetTheory_ops -> (num -> num) -> (num -> 'V) -> (num -> CL_Term_Term list) -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (uf:num -> num)
    (rhop:num -> 'V)
    (Idss:num -> CL_Term_Term list)
    (m:num) =
    CL_Semantics_idxSet L (uf m) rhop (Idss m)
End

(* Lean: ConLeche.Semantics.blockStepG  Semantics_Tower_BlockTower.lean:336 *)
Definition CL_Semantics_blockStepG_def:
  (CL_Semantics_blockStepG : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> (num -> CL_Term_Term list list) -> num -> 'V -> 'V -> 'V)
    (L:'V CL_SetTheory_ops)
    (w:num)
    (rhop:num -> 'V)
    (Chs:num -> CL_Term_Term list list)
    (m:num)
    (Y:'V)
    (t:'V) =
    CL_SetTheory_Tower_sumSet L w
      (CL_Semantics_sumFibre L w (CL_Semantics_cons t (CL_Semantics_cons Y rhop)) (Chs m))
End

(* Lean: ConLeche.Semantics.blockPhiG  Semantics_Tower_BlockTower.lean:343 *)
Definition CL_Semantics_blockPhiG_def:
  (CL_Semantics_blockPhiG : 'V CL_SetTheory_ops -> num -> num -> (num -> 'V) -> (num -> num) -> (num -> CL_Term_Term list) -> (num -> CL_Term_Term list list) -> (num -> 'V) -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (k:num)
    (w:num)
    (rhop:num -> 'V)
    (uf:num -> num)
    (Idss:num -> CL_Term_Term list)
    (Chs:num -> CL_Term_Term list list)
    (Xs:num -> 'V)
    (m:num) =
    CL_SetTheory_famOf L (CL_Semantics_blockStepG L w rhop Chs m (CL_Semantics_ndMkTowerSet L Xs 0 k))
      (CL_Semantics_idxSet L (uf m) rhop (Idss m))
End

(* Lean: ConLeche.Semantics.blockFamG  Semantics_Tower_BlockTower.lean:354 *)
Definition CL_Semantics_blockFamG_def:
  (CL_Semantics_blockFamG : 'V CL_SetTheory_ops -> num -> num -> (num -> 'V) -> (num -> num) -> (num -> CL_Term_Term list) -> (num -> CL_Term_Term list list) -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (k:num)
    (w:num)
    (rhop:num -> 'V)
    (uf:num -> num)
    (Idss:num -> CL_Term_Term list)
    (Chs:num -> CL_Term_Term list list) =
    CL_SetTheory_lfpTuple L w k (CL_Semantics_blockIdx L uf rhop Idss)
      (CL_Semantics_blockPhiG L k w rhop uf Idss Chs)
End
