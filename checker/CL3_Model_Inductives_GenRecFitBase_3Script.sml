Theory CL3_Model_Inductives_GenRecFitBase_3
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
  CL3_Model_Inductives_GenRecFitBase_1 CL3_Model_Inductives_GenRecFitBase_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.GenFit1  Model_Inductives_GenRecFitBase.lean:62 *)
Definition CL_Model_GenFit1_def:
  (CL_Model_GenFit1 : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> num -> CL_ConstantVal # num -> bool)
    (L:'V CL_SetTheory_ops)
    (envC:CL_Env)
    (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (pp:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (j:num)
    (i:num)
    (ctor:CL_ConstantVal # num) <=>
    !(psi:CL_Name -> num) (psij:CL_Name -> num).
      CL_Model_GenLv out psi psij j ctor ==>
      (!(rho:num -> 'V) (xs:CL_Term_Term list) (ps:CL_Term_Term list) (mid:CL_Term_Term).
         LENGTH xs = CL_BlockShape_rulePrefixAt pp j ==>
         (!(x:CL_Term_Term). MEM x xs ==> CL_Semantics_WellDenoted L rho x) ==>
         CL_Model_TeleFitPA L rho (CL_Model_blockRecTyAV (FST mpC) envC (CL_tgtRs out) psi j) xs mid ==>
         (!(p:CL_Term_Term). MEM p ps ==> CL_Semantics_WellDenoted L rho p) ==>
         CL_Model_GenPs L envC mpC pp out psi rho j xs ps ==>
         (?(r:CL_Term_Term).
            CL_Model_TeleFitPA L rho (CL_Model_blockRecCtorTy (FST mpC) envC (CL_tgtRs out) j i psij) ps r))
End

(* Lean: ConLeche.Model.GenFit2  Model_Inductives_GenRecFitBase.lean:72 *)
Definition CL_Model_GenFit2_def:
  (CL_Model_GenFit2 : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> num -> CL_ConstantVal # num -> bool)
    (L:'V CL_SetTheory_ops)
    (envC:CL_Env)
    (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (pp:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (j:num)
    (i:num)
    (ctor:CL_ConstantVal # num) <=>
    !(psi:CL_Name -> num) (psij:CL_Name -> num).
      CL_Model_GenLv out psi psij j ctor ==>
      (!(rho:num -> 'V) (xs:CL_Term_Term list) (ps:CL_Term_Term list) (mid:CL_Term_Term).
         LENGTH xs = CL_BlockShape_rulePrefixAt pp j ==>
         (!(x:CL_Term_Term). MEM x xs ==> CL_Semantics_WellDenoted L rho x) ==>
         CL_Model_TeleFitPA L rho (CL_Model_blockRecTyAV (FST mpC) envC (CL_tgtRs out) psi j) xs mid ==>
         (!(p:CL_Term_Term). MEM p ps ==> CL_Semantics_WellDenoted L rho p) ==>
         CL_Model_GenPs L envC mpC pp out psi rho j xs ps ==>
         (!(fs:CL_Term_Term list) (is:CL_Term_Term list) (restC:CL_Term_Term).
            LENGTH fs = SND ctor ==>
            LENGTH is = CL_BlockShape_majorIdxAt pp j - CL_BlockShape_rulePrefixAt pp j ==>
            (!(f:CL_Term_Term). MEM f fs ==> CL_Semantics_WellDenoted L rho f) ==>
            (!(i1:CL_Term_Term). MEM i1 is ==> CL_Semantics_WellDenoted L rho i1) ==>
            CL_Model_TeleFitPA L rho (CL_Model_blockRecCtorTy (FST mpC) envC (CL_tgtRs out) j i psij)
              (ps ++ fs)
              restC ==>
            CL_Model_IotaIndexPin L rho restC (CL_Model_tgtMajor out j).nPc (CL_BlockShape_majorIdxAt pp j)
              (CL_BlockShape_rulePrefixAt pp j)
              (xs ++ is) ==>
            (?(restR:CL_Term_Term).
               CL_Model_TeleFitPA L rho (CL_Model_blockRecTyAV (FST mpC) envC (CL_tgtRs out) psi j)
                 (xs ++ is ++ [CL_Term_Term_mkAppN (FST mpC (FST ctor).name psij) (ps ++ fs)])
                 restR)))
End
