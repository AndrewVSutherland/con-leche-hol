Theory CL3_Model_Env_LfpAcc_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Name CLT_SetTheory_Core
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt
  CLT_SetTheory_Derive_Tg CLT_Term_Syntax CLT_Semantics_Interp CLT_SetTheory_Derive_LfpTuple CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Semantics_Inductives_HoleAcc_1
  CL3_Semantics_Inductives_HoleAcc_2 CL3_Semantics_Inductives_HoleAcc_3 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Inductives_HoleMono_1
  CL3_Semantics_Inductives_HoleMono_2 CL3_Semantics_Inductives_TeleAcc_1 CL3_Semantics_Inductives_TeleAcc_2
  CL3_Semantics_Inductives_TeleAcc_3 CL3_SetModel_Access_1 CL3_SetModel_Access_3 CL3_SetModel_Access_5
  CL3_SetModel_Access_7 CL3_SetModel_Access_9 CL3_Model_Env_LfpAcc_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.LfpDatum.accRel  Model_Env_LfpAcc.lean:103 *)
Definition CL_Model_LfpDatum_accRel_def:
  (CL_Model_LfpDatum_accRel : 'V CL_SetTheory_ops -> 'V CL_Model_LfpDatum -> (CL_Name -> num) -> (num -> 'V) -> (num -> 'V) -> (num -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (D:'V CL_Model_LfpDatum)
    (psi:CL_Name -> num)
    (rhop:num -> 'V)
    (sigma:num -> 'V)
    (sigma':num -> 'V) =
    ?(X:num -> 'V) (Y:num -> 'V).
      CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X /\
      CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) Y /\
      sigma = CL_Model_LfpDatum_frame L D psi rhop X /\
      sigma' = CL_Model_LfpDatum_frame L D psi rhop Y
End
