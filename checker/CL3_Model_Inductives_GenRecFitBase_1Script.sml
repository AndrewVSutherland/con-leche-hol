Theory CL3_Model_Inductives_GenRecFitBase_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Verify_Level CLT3_Kernel_Inductives_BlockShape CLT_Model_Env_EnvModel
  CLT_Model_Env_Laws CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_Term_Syntax
  CL3_Model_Inductives_TargetRuleData_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_BlockDeclRun_1 CL3_Model_Inductives_BlockDeclRun_2 CL3_Model_Inductives_BlockDeclRun_3
  CL3_Model_Inductives_BlockDeclRun_4 CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2
  CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4 CL3_Model_Inductives_TargetOutRows_1
  CL3_Model_Inductives_TargetOutRows_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.GenPs  Model_Inductives_GenRecFitBase.lean:45 *)
Definition CL_Model_GenPs_def:
  (CL_Model_GenPs : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_Name -> num) -> (num -> 'V) -> num -> CL_Term_Term list -> CL_Term_Term list -> bool)
    (L:'V CL_SetTheory_ops)
    (envC:CL_Env)
    (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (pp:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (j:num)
    (xs:CL_Term_Term list)
    (ps:CL_Term_Term list) <=>
    LENGTH ps = (CL_Model_tgtMajor out j).nPc /\
    (!(q:num).
       q < (CL_Model_tgtMajor out j).nPc ==>
       CL_Semantics_interp L rho (CL_List_getD ps q CL_Term_instInhabitedTerm) =
         (if IS_SOME (CL_Model_tgtMajor out j).member then
            CL_Semantics_interp L rho (CL_List_getD xs q CL_Term_instInhabitedTerm)
          else
            CL_Semantics_interp L (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) xs) rho)
              (CL_List_getD (CL_Model_tgtOutDsa (FST mpC) envC pp out psi j) q CL_Term_instInhabitedTerm)))
End
