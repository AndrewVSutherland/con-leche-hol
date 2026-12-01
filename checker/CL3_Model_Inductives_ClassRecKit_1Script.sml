Theory CL3_Model_Inductives_ClassRecKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Univ
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote_VClosed CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Sep_1 CLT_SetTheory_Derive_Sep
  CL3_Model_Inductives_BlockRecGraph_1 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_4 CL3_Model_Inductives_BlockRecPreRun_5
  CL3_Model_Inductives_BlockRecPreRun_6 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_8 CL3_Model_Inductives_BlockRecPreRun_9
  CL3_Model_Inductives_BlockRecPreRun_10 CL3_Model_Inductives_BlockRecPreRun_11
  CL3_Model_Inductives_BlockRecPreRun_12 CL3_Model_Inductives_BlockRecPreRun_13
  CL3_Model_Inductives_BlockRecPreRun_14 CL3_Model_Inductives_BlockRecPreRun_15
  CL3_Model_Inductives_BlockRecPreRun_16 CL3_Model_Inductives_BlockRecPreRun_17
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3
  CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_UnionRec_1
  CL3_SetModel_GraphRec_1 CL3_SetModel_GraphRec_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.graphKitR  Model_Inductives_ClassRecKit.lean:83 *)
Definition CL_Model_graphKitR_def:
  (CL_Model_graphKitR : 'V CL_SetTheory_ops -> num -> num -> (num -> 'V) -> (num -> num) -> (num -> CL_Term_Term) -> (num -> num -> CL_Term_Term) -> ('V list -> num -> num -> 'V list -> 'V -> 'V list) -> ('V list -> num -> num -> 'V list -> 'V -> bool) -> ('V list -> num -> 'V) -> ('V list -> num -> 'V) -> (num -> num -> 'V list -> 'V) -> (num -> num) -> (num -> num) -> ('V list -> num -> 'V -> num -> 'V list -> bool) -> 'V list -> ('V -> num # (num # 'V list) -> bool) # (num # (num # 'V list) -> 'V) # ('V -> 'V) # (num # (num # 'V list) -> 'V -> 'V))
    (L:'V CL_SetTheory_ops)
    (ell:num)
    (KK:num)
    (rho:num -> 'V)
    (nCt:num -> num)
    (concl:num -> CL_Term_Term)
    (Rb0:num -> num -> CL_Term_Term)
    (ihv:'V list -> num -> num -> 'V list -> 'V -> 'V list)
    (call:'V list -> num -> num -> 'V list -> 'V -> bool)
    (Is:'V list -> num -> 'V)
    (Cr:'V list -> num -> 'V)
    (injX:num -> num -> 'V list -> 'V)
    (uX:num -> num)
    (nIdxX:num -> num)
    (fit:'V list -> num -> 'V -> num -> 'V list -> bool)
    (xs:'V list) =
    (CL_Model_graphDecG L Is injX nCt KK fit xs,
     CL_Model_graphPredG L Is Cr KK call xs,
     CL_Model_blockRecMot L KK concl uX nIdxX rho xs,
     CL_Model_blockGraphStep L rho Rb0 ihv xs)
End
