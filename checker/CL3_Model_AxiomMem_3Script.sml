Theory CL3_Model_AxiomMem_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT3_Kernel_StdAxioms CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Names CLT_Kernel_Env CL3_Model_AxiomMem_1
  CL3_Model_AxiomMem_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.propext_shapeS  Model_AxiomMem.lean:238 *)
Theorem CL_Model_propext_shapeS:
  !(type':CL_Expr).
    type' = (CL_propextA).type ==>
    type' =
      CL_Expr_forallE (CL_Expr_sort CL_Level_zero)
        (CL_Expr_forallE (CL_Expr_sort CL_Level_zero)
           (CL_Expr_forallE
              (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_iffName []) (CL_Expr_bvar 1)) (CL_Expr_bvar 0))
              (CL_Expr_app
                 (CL_Expr_app
                    (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero])
                       (CL_Expr_sort CL_Level_zero))
                    (CL_Expr_bvar 2))
                 (CL_Expr_bvar 1))))
Proof
  simp [CL_propextA_def, CL_BasisDSL_pi_def, CL_BasisDSL_piA_def,
        CL_BasisDSL_prop_def, CL_BasisDSL_ap2_def, CL_BasisDSL_ap3_def,
        CL_BasisDSL_cnst_def, CL_BasisDSL_bv_def]
QED
