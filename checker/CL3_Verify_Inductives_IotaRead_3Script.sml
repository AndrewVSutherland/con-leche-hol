Theory CL3_Verify_Inductives_IotaRead_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Quot CLT_Kernel_Env CLT3_Kernel_Inductives_IotaRead CLT_Kernel_Basis CLT_Kernel_Expr
  CLT_Kernel_Level CLT_Kernel_Name CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_IotaEq CLT_Kernel_Basis_Names
  CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq CL_Kernel_Expr_2 CLT3_Kernel_Env CL_Kernel_Expr_1
  CL3_Kernel_Inductives_IotaRead_1 CL3_Verify_Inductives_IotaRead_1 CL3_Verify_Inductives_IotaRead_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.quotInd_reads  Verify_Inductives_IotaRead.lean:413 *)
Theorem CL_quotInd_reads:
  !(a:CL_Name) (c:CL_Name) (f:CL_Name -> CL_ConstantInfo option).
    f CL_quotMkName = SOME (CL_ConstantInfo_atLps CL_quotMkA [c]) ==>
    (case CL_ConstantInfo_atLps CL_quotIndA [a] of
       CL_ConstantInfo_recInfo cv mI rP _ [rl] => CL_ruleReadsB f cv mI rP 0 rl
     | _ => F)
Proof
  rpt strip_tac >>
  simp [CL_ruleReadsB_def, CL_BasisDSL_ruleAt_def, CL_iotaPartsOf_def,
        CL_iotaPartsAt_def, CL_iotaFrame_def, CL_iotaPartsRel_def,
        CL_quotMkA_def, CL_quotIndA_def, CL_ConstantInfo_atLps_def,
        CL_ConstantVal_atLps_def, CL_RecRuleFire_atLps_def,
        CL_RecRule_ctorLevels_def, CL_RecRule_iotaParams_def, CL_minorsOf_def,
        CL_Expr_piTele_def, CL_motiveLevelQ_def, CL_listRel_def,
        CL_BasisDSL_piI_def, CL_BasisDSL_pi_def, CL_BasisDSL_lm_def,
        CL_BasisDSL_srt_def, CL_BasisDSL_bv_def, CL_BasisDSL_cnst_def,
        CL_BasisDSL_ap2_def, CL_BasisDSL_ap3_def, CL_BasisDSL_piA_def,
        CL_quotRel_def, CL_quotIndMotive_def, CL_quotIndMk_def, CL_BasisDSL_u_def,
        CL_Expr_instantiateLevelParams_def, CL_Expr_stripPis_def,
        CL_Expr_getAppFn_def, CL_Expr_getAppArgs_def, CL_Expr_piResult_def,
        CL_Expr_liftLooseBVars_def, CL_Expr_instantiateLift_def,
        CL_Expr_dropVars_def, CL_BasisDSL_prop_def, CL_Level_subst_def,
        CL_Level_subst_go_def, CL_ConstantInfo_toConstantVal_def,
        CL_List_getD_def, CL_Option_getD_def, CL_Expr_lvlEq_def] >>
  EVAL_TAC
QED
