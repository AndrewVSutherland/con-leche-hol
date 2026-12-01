Theory CL3_Model_Inductives_TargetNodeAdm_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CheckerBase CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Verify_Shift CLT_Model_Env_EnvModel
  CLT_Semantics_Sat CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_Denote_Lemmas CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_3
  CL3_Verify_Inductives_PosNodes_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockAbsRead_1 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_Model_Inductives_NestPosMono_1
  CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3 CL3_Model_Inductives_PosDerivNodes_1
  CL3_Model_Inductives_PosDerivNodes_2 CL3_Model_Inductives_PosDerivNodes_3
  CL3_Model_Inductives_TargetNodeList_2 CL3_Model_Inductives_TargetNodeList_4
  CL3_Model_Inductives_TargetNodeList_6 CL3_Model_Inductives_TargetNodeList_8
  CL3_Model_Inductives_TargetNodeTie_1 CL3_Semantics_NoBVar_1 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_TargetNodeAdm_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.holeOwnerF  Model_Inductives_TargetNodeAdm.lean:88 *)
Definition CL_Model_holeOwnerF_def:
  (CL_Model_holeOwnerF : CL_PosTree list -> (num -> num) -> num -> num -> num -> num) (ns:CL_PosTree list)
    (par:num -> num)
    0
    _
    _ =
    0 /\
  (CL_Model_holeOwnerF : CL_PosTree list -> (num -> num) -> num -> num -> num -> num) (ns:CL_PosTree list)
    (par:num -> num)
    (SUC (f:num))
    (b:num)
    (i:num) =
    (if i < LENGTH (CL_PosTree_anc (CL_List_getD ns (par b - 1) CL_instInhabitedPosTree)) /\ par b < b then
       CL_Model_holeOwnerF ns par f (par b) i
     else
       par b)
End

(* Lean: ConLeche.Model.holeOwner  Model_Inductives_TargetNodeAdm.lean:98 *)
Definition CL_Model_holeOwner_def:
  (CL_Model_holeOwner : CL_PosTree list -> (num -> num) -> num -> num -> num) (ns:CL_PosTree list)
    (par:num -> num)
    (b:num)
    (i:num) =
    CL_Model_holeOwnerF ns par (b + 1) b i
End
