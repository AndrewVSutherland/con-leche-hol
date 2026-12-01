Theory CL3_Model_Inductives_TargetNodeList_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote
  CLT_Model_Env_EnvModel CLT_Semantics_Sat CLT_SetTheory_Derive_LfpTuple CLT_Verify_Denote_Lemmas
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_5
  CL3_Model_Inductives_TargetClasses_6 CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetNodeRb_1
  CL3_Model_Inductives_TargetNodeTie_1 CL3_Model_Inductives_TargetRuleData_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_3
  CL3_Verify_Inductives_PosNodes_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_TargetClass_1
  CL3_Model_Inductives_TargetNodeList_2 CL3_Model_Inductives_TargetNodeList_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.NodeListCover  Model_Inductives_TargetNodeList.lean:172 *)
Definition CL_Model_NodeListCover_def:
  (CL_Model_NodeListCover : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> CL_NestCtx -> 'V CL_Model_BlockData -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_PosTree list -> (CL_Name -> num) -> (num -> 'V) -> 'V list -> num -> CL_Expr list -> bool)
    (L:'V CL_SetTheory_ops)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (envC:CL_Env)
    (ctx:CL_NestCtx)
    (d:'V CL_Model_BlockData)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (ns:CL_PosTree list)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (FF:num)
    (formerTys:CL_Expr list) <=>
    !(c:num).
      c < LENGTH (CL_tgtRs out) ==>
      (CL_Model_tgtMajor out c).member = NONE ==>
      CL_Model_tgtClsG L d acval envC p out psi rho xs c ==>
      (?(t:CL_PosTree). MEM t ns /\ CL_Model_NodeMajor FF envC p formerTys ctx (CL_Model_tgtMajor out c) t)
End
