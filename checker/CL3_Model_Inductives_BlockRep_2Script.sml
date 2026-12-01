Theory CL3_Model_Inductives_BlockRep_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat
  CLT_SetModel_TupleTower CLT_SetTheory_Core CLT_Term_Subst CLT_Term_Syntax CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Tg CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2
  CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2 CL3_Model_Inductives_FixKit_3
  CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6 CL3_Model_Inductives_FixKit_7
  CL3_Model_Inductives_FixKit_8 CL3_Model_Inductives_FixKit_9 CL3_Model_Inductives_FixKit_10
  CL3_Model_Inductives_FixKit_11 CL3_Model_Inductives_FixKit_12 CL3_Model_Inductives_FixKit_13
  CL3_Model_Inductives_FixKit_14 CL3_Model_Inductives_FixKit_15 CL3_Model_Inductives_FixKit_16
  CL3_Model_Inductives_FixKit_17 CL3_Model_Inductives_FixKit_18 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_Access_1 CL3_SetModel_Access_3
  CL3_SetModel_Access_5 CL3_SetModel_Access_7 CL3_SetModel_Access_9 CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_Model_Inductives_BlockRep_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockData.idx  Model_Inductives_BlockRep.lean:179 *)
Definition CL_Model_BlockData_idx_def:
  (CL_Model_BlockData_idx : 'V CL_SetTheory_ops -> 'V CL_Model_BlockData -> (CL_Name -> num) -> (num -> 'V) -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (d:'V CL_Model_BlockData)
    (psi:CL_Name -> num)
    (rhop:num -> 'V)
    (c:num) =
    CL_Semantics_idxSet L (d.uM c psi) rhop (CL_Model_BlockData_IdsM d c psi)
End
