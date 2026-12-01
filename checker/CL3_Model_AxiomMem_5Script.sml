Theory CL3_Model_AxiomMem_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Basis_Builder CLT_Kernel_Expr CLT3_Kernel_StdAxioms CLT_Kernel_Env CLT_Verify_EnvPreds
  CLT_Term_Syntax CL_Verify_Denote_1 CLT_Kernel_Name CLT_Kernel_Level CLT_Verify_Level CLT_Verify_Denote CL3_Verify_Level_1
  CL3_Model_AxiomMem_1 CL3_Model_AxiomMem_2 CL3_Model_AxiomMem_3 CL3_Model_AxiomMem_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.nonempty_shapeS  Model_AxiomMem.lean:339 *)
Theorem CL_Model_nonempty_shapeS:
  !(ty:CL_Expr).
    ty = (CL_ConstantInfo_toConstantVal CL_nonemptyA).type ==>
    ty = CL_Expr_forallE (CL_Expr_sort (CL_Level_param CL_uN)) (CL_Expr_sort CL_Level_zero)
Proof
  simp [CL_nonemptyA_def, CL_ConstantInfo_toConstantVal_def,
        CL_BasisDSL_pi_def, CL_BasisDSL_srt_def, CL_BasisDSL_u_def,
        CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def,
        CL_BasisDSL_prop_def]
QED

(* Lean: ConLeche.Model.nonemptyIntro_shapeS  Model_AxiomMem.lean:348 *)
Theorem CL_Model_nonemptyIntro_shapeS:
  !(ty:CL_Expr).
    ty = (CL_ConstantInfo_toConstantVal CL_nonemptyIntroA).type ==>
    ty =
      CL_Expr_forallE (CL_Expr_sort (CL_Level_param CL_uN))
        (CL_Expr_forallE (CL_Expr_bvar 0)
           (CL_Expr_app (CL_Expr_const CL_nonemptyName [CL_Level_param CL_uN]) (CL_Expr_bvar 1)))
Proof
  simp [CL_nonemptyIntroA_def, CL_ConstantInfo_toConstantVal_def,
        CL_BasisDSL_pi_def, CL_BasisDSL_srt_def, CL_BasisDSL_u_def,
        CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def,
        CL_BasisDSL_bv_def, CL_BasisDSL_cnst_def]
QED

(* Lean: ConLeche.Model.nonemptyRec_shapeS  Model_AxiomMem.lean:359 *)
Theorem CL_Model_nonemptyRec_shapeS:
  !(ty:CL_Expr).
    ty = (CL_ConstantInfo_toConstantVal CL_nonemptyRecA).type ==>
    ty =
      CL_Expr_forallE (CL_Expr_sort (CL_Level_param CL_uN))
        (CL_Expr_forallE
           (CL_Expr_forallE
              (CL_Expr_app (CL_Expr_const CL_nonemptyName [CL_Level_param CL_uN]) (CL_Expr_bvar 0))
              (CL_Expr_sort CL_Level_zero))
           (CL_Expr_forallE
              (CL_Expr_forallE (CL_Expr_bvar 1)
                 (CL_Expr_app (CL_Expr_bvar 1)
                    (CL_Expr_app
                       (CL_Expr_app (CL_Expr_const CL_nonemptyIntroName [CL_Level_param CL_uN])
                          (CL_Expr_bvar 2))
                       (CL_Expr_bvar 0))))
              (CL_Expr_forallE
                 (CL_Expr_app (CL_Expr_const CL_nonemptyName [CL_Level_param CL_uN]) (CL_Expr_bvar 2))
                 (CL_Expr_app (CL_Expr_bvar 2) (CL_Expr_bvar 0)))))
Proof
  simp [CL_nonemptyRecA_def, CL_ConstantInfo_toConstantVal_def,
        CL_BasisDSL_pi_def, CL_BasisDSL_srt_def, CL_BasisDSL_u_def,
        CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def,
        CL_BasisDSL_bv_def, CL_BasisDSL_cnst_def, CL_BasisDSL_prop_def,
        CL_BasisDSL_ap2_def]
QED

(* Lean: ConLeche.Model.denote_selfParam_constS  Model_AxiomMem.lean:380 *)
Theorem CL_Model_denote_selfParam_constS:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) (d:num) (n:CL_Name) (ci:CL_ConstantInfo).
    CL_Env_findQ env n = SOME ci ==>
    (CL_ConstantInfo_toConstantVal ci).levelParams = [CL_uN] ==>
    CL_Verify_denote acval env psi d (CL_Expr_const n [CL_Level_param CL_uN]) = SOME (acval n psi)
Proof
  rpt strip_tac
  >> qspecl_then [`env`, `psi`, `acval`, `d`, `n`, `[CL_Level_param CL_uN]`, `ci`]
       mp_tac CL_Verify_denote_const
  >> simp []
  >> `CL_Level_substFn psi [CL_uN] [CL_Level_param CL_uN] = psi` by
       (simp [FUN_EQ_THM, CL_Level_substFn_def, CL_Level_eval_def] >>
        gen_tac >> IF_CASES_TAC >> gvs [])
  >> simp []
QED
