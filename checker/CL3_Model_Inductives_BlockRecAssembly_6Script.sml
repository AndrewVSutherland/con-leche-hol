Theory CL3_Model_Inductives_BlockRecAssembly_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Term_Syntax
  CLT3_Kernel_Env CLT_Model_Env_EnvModel CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_Verify_Denote_VClosed
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Model_Inductives_BlockRecMem_1
  CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3
  CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Kernel_TypeChecker_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2
  CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_BlockRecAssembly_1
  CL3_Model_Inductives_BlockRecAssembly_2 CL3_Model_Inductives_BlockRecAssembly_3
  CL3_Model_Inductives_BlockRecAssembly_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.NestedFiresOk  Model_Inductives_BlockRecAssembly.lean:212 *)
Definition CL_Model_NestedFiresOk_def:
  (CL_Model_NestedFiresOk : CL_Env -> CL_BlockShape -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> (num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> CL_RecRuleFire) -> bool)
    (envC:CL_Env)
    (p:CL_BlockShape)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (fireOf:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> CL_RecRuleFire) <=>
    !(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
      oEL j rs = SOME r ==>
      (!(lvls:CL_Level list) (pins:CL_Expr list).
         fireOf j r = CL_RecRuleFire_nested lvls pins ==>
         CL_BlockShape_rulePrefixAt p j <= CL_BlockShape_majorIdxAt p j /\
         (!(l:CL_Level). MEM l lvls ==> CL_Level_allParamsDefined (FST r).levelParams l) /\
         (!(pin:CL_Expr).
            MEM pin pins ==>
            ~CL_Expr_hasFvar pin /\
            CL_Expr_allLevelParamsDefined (FST r).levelParams pin /\
            CL_Expr_constsResolve envC pin /\
            CL_Expr_looseBVarsBounded (CL_BlockShape_rulePrefixAt p j) pin) /\
         (?(pre:CL_Expr list) (dom:CL_Expr) (body:CL_Expr) (D:CL_Name).
            CL_Expr_stripPis (CL_BlockShape_majorIdxAt p j) (FST r).type =
              SOME (pre, CL_Expr_forallE dom body) /\
            CL_Expr_getAppFn dom = CL_Expr_const D lvls /\
            CL_Expr_getAppArgs dom =
              MAP (CL_Expr_liftLooseBVars (CL_BlockShape_majorIdxAt p j - CL_BlockShape_rulePrefixAt p j) 0)
                pins ++
                MAP
                  (\(i:num).
                     CL_Expr_bvar (CL_BlockShape_majorIdxAt p j - CL_BlockShape_rulePrefixAt p j - 1 - i))
                  (COUNT_LIST (CL_BlockShape_majorIdxAt p j - CL_BlockShape_rulePrefixAt p j))))
End
