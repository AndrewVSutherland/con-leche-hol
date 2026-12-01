Theory CL3_Model_BasisEmpty_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Denote_1 CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Verify_EnvPreds CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Basis_Empty CLT_Verify_Denote_Pinned CLT_Kernel_Level
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote CL3_Model_Env_EnvModel_1
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4
  CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9
  CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Semantics_BasisType_1 CL3_Model_BasisEmpty_1
  CL3_Model_BasisEmpty_2 CLT_Kernel_Basis_Builder CLT_Term_Const CLT_Prelude
  CL3_Term_Const_1 CL_Term_Subst_1 CLT_Term_Subst
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denote_emptyRecA_type  Model_BasisEmpty.lean:99 *)
Theorem CL_Model_denote_emptyRecA_type:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(A:(CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num).
          CL_Env_findQ env CL_emptyName = SOME CL_emptyI ==>
          CL_Verify_denote (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_emptyRecA) A)
            <| consts := (CL_emptyRecA :: env.consts) ; tables := env.tables |>
            psi
            0
            (CL_ConstantInfo_toConstantVal CL_emptyRecA).type =
            SOME
              (CL_Term_Term_pi
                 (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_empty [1])
                    (CL_Term_Term_sort (psi CL_uN)))
                 (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_empty [1])
                    (CL_Term_Term_app (CL_Term_Term_bvar 1) (CL_Term_Term_bvar 0))))))
Proof
  rpt strip_tac >>
  ‘CL_emptyName <> CL_ConstantInfo_name CL_emptyRecA’ by EVAL_TAC >>
  ‘m CL_emptyName psi = CL_Term_Term_const CL_Term_BConst_empty [1]’ by
    (drule_then (qspecl_then [‘env’, ‘m’] mp_tac) CL_Model_EnvModel_acval_pinned >>
     simp [] >>
     disch_then (qspecl_then [‘CL_emptyName’, ‘CL_emptyI’] mp_tac) >>
     simp [] >>
     ‘MEM CL_emptyName CL_reservedBasisNames’ by EVAL_TAC >>
     asm_simp_tac (srw_ss ()) [] >>
     disch_then (qspecl_then [‘psi’, ‘CL_Term_Term_const CL_Term_BConst_empty [1]’] mp_tac) >>
     ‘CL_Verify_pinnedStructT CL_emptyName psi =
        SOME (CL_Term_Term_const CL_Term_BConst_empty [1])’ by EVAL_TAC >>
     ‘CL_pinnedInfo CL_emptyName = CL_emptyI’ by EVAL_TAC >>
     simp []) >>
  ‘!d. CL_Verify_denote
          (CL_Verify_acvalWith m (CL_ConstantInfo_name CL_emptyRecA) A)
          <| consts := CL_emptyRecA :: env.consts; tables := env.tables |>
          psi d (CL_Expr_const CL_emptyName []) =
       SOME (CL_Term_Term_const CL_Term_BConst_empty [1])’ by
    (gen_tac >>
     ‘CL_Env_findQ <| consts := CL_emptyRecA :: env.consts; tables := env.tables |>
        CL_emptyName = SOME CL_emptyI’ by
       (‘CL_ConstantInfo_name CL_emptyRecA <> CL_emptyName’ by metis_tac [] >>
        fs [CL_Env_findQ_def, FIND_thm]) >>
     ‘(CL_ConstantInfo_toConstantVal CL_emptyI).levelParams = []’ by EVAL_TAC >>
     qspecl_then [‘<| consts := CL_emptyRecA :: env.consts; tables := env.tables |>’,
       ‘CL_Verify_acvalWith m (CL_ConstantInfo_name CL_emptyRecA) A’,
       ‘psi’, ‘d’, ‘CL_emptyName’, ‘CL_emptyI’] mp_tac CL_Model_denote_levelless_const >>
     simp [CL_Verify_acvalWith_ne]) >>
  ‘(CL_ConstantInfo_toConstantVal CL_emptyRecA).type =
     CL_Expr_forallE
       (CL_Expr_forallE (CL_Expr_const CL_emptyName []) (CL_Expr_sort (CL_Level_param CL_uN)))
       (CL_Expr_forallE (CL_Expr_const CL_emptyName [])
          (CL_Expr_app (CL_Expr_bvar 1) (CL_Expr_bvar 0)))’ by
    simp [CL_emptyRecA_def, CL_ConstantInfo_toConstantVal_def, CL_BasisDSL_pi_def,
          CL_BasisDSL_cnst_def, CL_BasisDSL_srt_def, CL_BasisDSL_bv_def,
          CL_BasisDSL_u_def, CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def] >>
  asm_simp_tac (srw_ss ()) [CL_Verify_denote_forallE, CL_Verify_denote_sort,
    CL_Verify_denote_fvar, CL_Verify_denote_app, CL_Expr_instantiate1_def, CL_Level_eval_def]
QED

(* Lean: ConLeche.Model.emptyRecA_reading_eq  Model_BasisEmpty.lean:134 *)
Theorem CL_Model_emptyRecA_reading_eq:
  !(psi:CL_Name -> num).
    CL_Term_Term_pi
      (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_empty [1]) (CL_Term_Term_sort (psi CL_uN)))
      (CL_Term_Term_pi (CL_Term_Term_const CL_Term_BConst_empty [1])
         (CL_Term_Term_app (CL_Term_Term_bvar 1) (CL_Term_Term_bvar 0))) =
      CL_Semantics_BConst_typeAV CL_Term_BConst_emptyRec [1; psi CL_uN]
Proof
  simp [CL_Semantics_BConst_typeAV_def, CL_Semantics_arrowA_def,
        CL_Term_emptyT_def, CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_THM,
        CL_Term_Term_lift_def, CL_Term_Term_liftN_def]
QED
