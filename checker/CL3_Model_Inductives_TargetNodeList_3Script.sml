Theory CL3_Model_Inductives_TargetNodeList_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote
  CLT_Model_Env_EnvModel CLT_Semantics_Sat CLT_SetTheory_Derive_LfpTuple CLT_Verify_Denote_Lemmas
  CLT_Verify_Shift CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_TargetNodeRb_1
  CL3_Model_Inductives_TargetNodeTie_1 CL3_Model_Inductives_TargetNodeTie_2
  CL3_Model_Inductives_TargetRuleData_1 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Verify_Inductives_PosNodes_1 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4
  CL3_Model_Cover_5 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_TargetClass_1 CL3_Model_Inductives_TargetClass_2
  CL3_Model_Inductives_TargetNodeList_1 CL3_Model_Inductives_TargetNodeList_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.nlFr  Model_Inductives_TargetNodeList.lean:68 *)
Definition CL_Model_nlFr_def:
  (CL_Model_nlFr : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> CL_NestCtx -> 'V CL_Model_BlockData -> CL_PosTree list -> (CL_Name -> num) -> (num -> 'V) -> 'V list -> num -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (envC:CL_Env)
    (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (ctx:CL_NestCtx)
    (d:'V CL_Model_BlockData)
    (ns:CL_PosTree list)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (b:num) =
    if b = 0 then
      CL_Semantics_consList (TAKE d.nP xs) rho
    else
      CL_Model_nodeFr L (FST mpC) envC ctx psi rho xs (CL_List_getD ns (b - 1) CL_instInhabitedPosTree)
End

(* Lean: ConLeche.Model.nlLive  Model_Inductives_TargetNodeList.lean:73 *)
Definition CL_Model_nlLive_def:
  (CL_Model_nlLive : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> CL_NestCtx -> 'V CL_Model_BlockData -> CL_PosTree list -> (CL_Name -> num) -> (num -> 'V) -> 'V list -> num -> bool)
    (L:'V CL_SetTheory_ops)
    (envC:CL_Env)
    (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (ctx:CL_NestCtx)
    (d:'V CL_Model_BlockData)
    (ns:CL_PosTree list)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (b:num) <=>
    if b = 0 then
      T
    else
      CL_Model_LfpDatum_FrFit L (CL_Model_nlDb L envC mpC d ns b) (CL_Model_nlpsi envC ns psi b)
        (CL_Model_nlFr L envC mpC ctx d ns psi rho xs b)
End
