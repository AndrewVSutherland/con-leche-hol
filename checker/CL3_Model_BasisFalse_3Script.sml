Theory CL3_Model_BasisFalse_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Denote_1 CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Verify_EnvPreds CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Verify_Denote_Pinned CLT_Kernel_Level CLT_Kernel_Basis_False
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote CL3_Model_Env_EnvModel_1
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4
  CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9
  CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Semantics_BasisType_1 CL3_Model_BasisFalse_1
  CL3_Model_BasisFalse_2 CLT_Kernel_Basis_Builder CLT_Term_Const CL3_Term_Const_1 CLT_Prelude
  CL_EvalLemmas CLT_Term_Subst CL_Term_Subst_1 CLT_Verify_Level
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denote_falseRecA_type  Model_BasisFalse.lean:104 *)
Theorem CL_Model_denote_falseRecA_type:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num).
          CL_Env_findQ env CL_falseName = SOME CL_falseI ==>
          CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_falseRecA) A)
            <| consts := (CL_falseRecA :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_ConstantInfo_toConstantVal CL_falseRecA).type =
            SOME
              (CL_Term_Term_pi
                 (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_empty [0])
                    (CL_Term_Term_sort (psi CL_uN)))
                 (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_empty [0])
                    (CL_Term_Term_app (CL_Term_Term_bvar 1) (CL_Term_Term_bvar 0))))))
Proof
  rpt strip_tac >>
  ‘CL_ConstantInfo_name CL_falseRecA <> CL_falseName’ by
    simp [CL_falseRecA_def, CL_ConstantInfo_name_def,
          CL_ConstantInfo_toConstantVal_def, CL_falseName_def] >>
  ‘CL_falseName <> CL_ConstantInfo_name CL_falseRecA’ by metis_tac [] >>
  ‘MEM CL_falseName CL_reservedBasisNames /\
   CL_Verify_pinnedStructT CL_falseName psi = SOME (CL_Term_Term_const CL_Term_BConst_empty [0]) /\
   CL_pinnedInfo CL_falseName = CL_falseI’ by
     simp [CL_reservedBasisNames_def, CL_Verify_pinnedStructT_def,
           CL_pinnedInfo_def, CL_falseName_def, CL_natName_def,
           CL_natZeroName_def, CL_natSuccName_def, CL_emptyName_def,
           CL_eqName_def, CL_eqReflName_def, CL_Str_11] >>
  ‘CL_Env_findQ <| consts := CL_falseRecA :: env.consts; tables := env.tables |>
      CL_falseName = SOME CL_falseI’ by
    fs [CL_Env_findQ_def, FIND_thm] >>
  ‘(CL_ConstantInfo_toConstantVal CL_falseI).levelParams = []’ by
    simp [CL_falseI_def, CL_falseA_def, CL_ConstantInfo_toConstantVal_def] >>
  ‘CL_Level_substFn psi [] [] = psi’ by simp [FUN_EQ_THM, CL_Level_substFn_def] >>
  ‘m CL_falseName psi = CL_Term_Term_const CL_Term_BConst_empty [0]’ by
    (fs [CL_Model_EnvModel_def] >>
     qpat_x_assum ‘CL_Verify_BasisPinnedTT env m’
       (mp_tac o Q.SPECL [‘CL_falseName’, ‘CL_falseI’] o
         REWRITE_RULE [CL_Verify_BasisPinnedTT_def]) >>
     simp [CL_Verify_pinVal_def] >>
     disch_then (mp_tac o Q.SPECL [‘CL_Term_Term_const CL_Term_BConst_empty [0]’, ‘psi’] o CONJUNCT2 o CONJUNCT2) >>
     simp []) >>
  ‘!d. CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_falseRecA) A)
          <| consts := CL_falseRecA :: env.consts; tables := env.tables |>
          psi d (CL_Expr_const CL_falseName []) =
        SOME (CL_Term_Term_const CL_Term_BConst_empty [0])’ by
    (gen_tac >>
     ‘CL_Verify_acvalWith m (CL_ConstantInfo_name CL_falseRecA) A CL_falseName psi =
        CL_Term_Term_const CL_Term_BConst_empty [0]’ by
       simp [CL_Verify_acvalWith_def] >>
     simp [Once CL_Verify_denote_def]) >>
  ‘(CL_ConstantInfo_toConstantVal CL_falseRecA).type =
     CL_Expr_forallE
       (CL_Expr_forallE (CL_Expr_const CL_falseName []) (CL_Expr_sort (CL_Level_param CL_uN)))
       (CL_Expr_forallE (CL_Expr_const CL_falseName [])
         (CL_Expr_app (CL_Expr_bvar 1) (CL_Expr_bvar 0)))’ by
    simp [CL_falseRecA_def, CL_ConstantInfo_toConstantVal_def,
          CL_BasisDSL_pi_def, CL_BasisDSL_cnst_def, CL_BasisDSL_srt_def,
          CL_BasisDSL_bv_def, CL_BasisDSL_u_def, CL_BasisDSL_uN_def,
          CL_BasisDSL_bn_def, CL_uN_def] >>
  asm_simp_tac (srw_ss()) [CL_Verify_denote_forallE, CL_Verify_denote_sort,
    CL_Verify_denote_app, CL_Verify_denote_fvar, CL_Expr_instantiate1_def,
    CL_Level_eval_def]
QED

(* Lean: ConLeche.Model.falseRecA_reading_eq  Model_BasisFalse.lean:139 *)
Theorem CL_Model_falseRecA_reading_eq:
  !(psi:CL_Name -> num).
    CL_Term_Term_pi
      (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_empty [0]) (CL_Term_Term_sort (psi CL_uN)))
      (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_empty [0])
         (CL_Term_Term_app (CL_Term_Term_bvar 1) (CL_Term_Term_bvar 0))) =
      CL_Semantics_BConst_typeAV CL_Term_BConst_emptyRec [0; psi CL_uN]
Proof
  simp [CL_Semantics_BConst_typeAV_def, CL_Semantics_arrowA_def,
        CL_Term_emptyT_def, CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def,
        oEL_def, CL_Term_Term_lift_def, CL_Term_Term_liftN_def]
QED
