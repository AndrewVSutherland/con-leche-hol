Theory CL3_Model_AxiomMem_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Basis_Builder CLT3_Kernel_StdAxioms CLT_Kernel_Expr CLT_Kernel_Env CLT_Verify_EnvPreds
  CL3_Model_AxiomMem_1 CL3_Model_AxiomMem_2 CL3_Model_AxiomMem_3 CL3_Model_AxiomMem_4 CL3_Model_AxiomMem_5
  CL3_Model_AxiomMem_6 CL3_Model_AxiomMem_7 CL3_Model_AxiomMem_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.choice_shapeS  Model_AxiomMem.lean:584 *)
Theorem CL_Model_choice_shapeS:
  !(type':CL_Expr).
    type' = (CL_choiceA).type ==>
    type' =
      CL_Expr_forallE (CL_Expr_sort (CL_Level_param CL_uN))
        (CL_Expr_forallE
           (CL_Expr_app (CL_Expr_const CL_nonemptyName [CL_Level_param CL_uN]) (CL_Expr_bvar 0))
           (CL_Expr_bvar 1))
Proof
  simp [CL_choiceA_def, CL_BasisDSL_pi_def, CL_BasisDSL_piA_def,
        CL_BasisDSL_srt_def, CL_BasisDSL_cnst_def, CL_BasisDSL_bv_def,
        CL_BasisDSL_u_def, CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def]
QED
