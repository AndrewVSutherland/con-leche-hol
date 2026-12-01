Theory CL3_Model_Inductives_TargetIhData_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name
  CLT_Term_Syntax CLT_Verify_Denote CLT_SetTheory_Core CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRecData_16
  CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.tgtFdomsAV  Model_Inductives_TargetIhData.lean:52 *)
Definition CL_Model_tgtFdomsAV_def:
  (CL_Model_tgtFdomsAV : CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> (CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (psi:CL_Name -> num)
    (j:num)
    (i:num) =
    CL_Model_readOpenedDoms acval env psi (CL_Model_tgtRP p j) (CL_Model_tgtFieldFvs p out j i)
End

(* Lean: ConLeche.Model.tgtEsAV  Model_Inductives_TargetIhData.lean:58 *)
Definition CL_Model_tgtEsAV_def:
  (CL_Model_tgtEsAV : CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> (CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (psi:CL_Name -> num)
    (j:num)
    (i:num) =
    MAP
      (\(e:CL_Expr).
         CL_Option_getD (CL_Verify_denote acval env psi (CL_Model_tgtB p out j i) e)
           CL_Term_instInhabitedTerm)
      (DROP (CL_Model_tgtMajor out j).nPc (CL_Expr_getAppArgs (CL_Model_tgtCbody p out j i)))
End

(* Lean: ConLeche.Model.tgtMkAV  Model_Inductives_TargetIhData.lean:64 *)
Definition CL_Model_tgtMkAV_def:
  (CL_Model_tgtMkAV : CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> (CL_Name -> num) -> num -> num -> CL_Term_Term)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (psi:CL_Name -> num)
    (j:num)
    (i:num) =
    CL_Option_getD
      (CL_Verify_denote acval env psi (CL_Model_tgtB p out j i)
         (CL_Expr_mkAppN
            (CL_Expr_const (FST (CL_Model_tgtCtorOf out j i)).name (CL_Model_tgtMajor out j).lvls)
            ((CL_Model_tgtMajor out j).ds ++ CL_Model_tgtFieldFvs p out j i)))
      CL_Term_instInhabitedTerm
End
