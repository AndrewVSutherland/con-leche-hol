Theory CL3_Model_BasisFalse_4
Ancestors
  CL_EvalLemmas CLT_Semantics_WellDenoted CLT_Verify_Denote_VClosed
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT3_Kernel_TrustAxioms CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax
  CLT_Kernel_Basis_Builder CLT_Verify_EnvPreds CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_Verify_Denote_Pinned CLT_Kernel_Basis_False CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_EnvWF
  CLT_Model_Currency CLT_Verify_Denote CLT_Kernel_CoreDefs CLT_Verify_Inductives_NestedRead CLT_Kernel_ExprOps
  CLT_Kernel_PropWhen CLT3_Kernel_Env CLT_Kernel_Level CL3_Model_BasisStep_1 CL3_Model_BasisStep_2
  CL3_Semantics_BasisOk_1 CL3_Semantics_BasisOk_2 CL3_Semantics_BasisOk_3 CL3_Model_BasisTypeOk_1
  CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5
  CL3_Model_Install_6 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Semantics_BasisType_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_EnvPreds_1 CL3_Semantics_Decl_1 CL3_Model_BasisFalse_1
  CL3_Model_BasisFalse_2 CL3_Model_BasisFalse_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

val false_name_simps =
  [CL_falseName_def, CL_natName_def, CL_natZeroName_def, CL_natSuccName_def,
   CL_eqName_def, CL_eqReflName_def, CL_emptyName_def, CL_Str_11];
val false_rec_simps =
  [CL_falseRecA_def, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def];
val false_natop_simps =
  [CL_natOpName_def, CL_natOpNames_def, CL_natDivModNames_def,
   CL_natPredName_def, CL_natAddName_def, CL_natSubName_def, CL_natMulName_def,
   CL_natPowName_def, CL_natBeqName_def, CL_natBleName_def, CL_natDivName_def,
   CL_natModName_def, CL_natGcdName_def, CL_natLandName_def, CL_natLorName_def,
   CL_natXorName_def, CL_natShiftLeftName_def, CL_natShiftRightName_def];

Theorem falseRec_levels[local]:
  (CL_ConstantInfo_toConstantVal CL_falseRecA).levelParams = [CL_uN]
Proof
  simp (false_rec_simps @ [CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def])
QED

Theorem falseRec_cons_head[local]:
  !env. CL_EnvWF <| consts := CL_falseRecA :: env.consts; tables := env.tables |> ==>
    CL_Model_ConsHead env CL_falseRecA (\psi. CL_Term_Term_const CL_Term_BConst_emptyRec [0; psi CL_uN])
Proof
  rpt strip_tac >> irule CL_Model_ConsHead_ofBasis >>
  simp (false_rec_simps @ false_name_simps @
        [CL_Term_Term_Closed_def, CL_Term_Term_bvarsBelow_def,
         CL_pinnedInfo_def, CL_Verify_pinnedStructT_def]) >>
  gvs false_rec_simps
QED

(* Lean: ConLeche.Model.extendFalseRec  Model_BasisFalse.lean:146 *)
Theorem CL_Model_extendFalseRec:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Env_findQ env CL_falseName = SOME CL_falseI ==>
       CL_Env_findQ env (CL_ConstantInfo_name CL_falseRecA) = NONE ==>
       CL_EnvWF <| consts := (CL_falseRecA :: env.consts) ; tables := env.tables |> ==>
       (!(ex:CL_Name list).
          CL_Model_CoverTo L env mp ex <| consts := (CL_falseRecA :: env.consts) ; tables := env.tables |>
            ex))
Proof
  rpt strip_tac >>
  `!psi. CL_Verify_denote
     (CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name CL_falseRecA)
       (\p. CL_Term_Term_const CL_Term_BConst_emptyRec [0; p CL_uN]))
     <| consts := CL_falseRecA :: env.consts; tables := env.tables |> psi 0
     (CL_ConstantInfo_toConstantVal CL_falseRecA).type =
       SOME (CL_Semantics_BConst_typeAV CL_Term_BConst_emptyRec [0; psi CL_uN])`
    by (gen_tac >> REWRITE_TAC [GSYM CL_Model_falseRecA_reading_eq] >>
        qpat_x_assum `CL_SetTheory L` (fn st =>
          qspecl_then [`env`, `FST mp`] mp_tac
            (MATCH_MP CL_Model_denote_falseRecA_type st)) >>
        impl_tac >- simp [] >>
        disch_then (qspecl_then
          [`\p. CL_Term_Term_const CL_Term_BConst_emptyRec [0; p CL_uN]`, `psi`] mp_tac) >>
        simp []) >>
  qpat_x_assum `CL_SetTheory L` (fn st => assume_tac st >>
    qspecl_then [`env`,`mp`] mp_tac (MATCH_MP CL_Model_coverTo_cons st)) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`CL_falseRecA`,
    `\psi. CL_Term_Term_const CL_Term_BConst_emptyRec [0; psi CL_uN]`, `ex`] mp_tac) >>
  simp [] >>
  impl_tac >- simp false_rec_simps >>
  impl_tac >-
    (qpat_x_assum `CL_SetTheory L` (fn st => assume_tac st >>
       qspecl_then [`env`,`mp`] mp_tac
         (MATCH_MP CL_Model_declStep_preserves_of_basis_cons st)) >>
     impl_tac >- simp [] >>
     disch_then (qspecl_then [`CL_falseRecA`,
       `\psi. CL_Term_Term_const CL_Term_BConst_emptyRec [0; psi CL_uN]`] mp_tac) >>
     simp [falseRec_cons_head, CL_Semantics_WellDenoted_def] >>
     simp [CL_Semantics_interp_def, falseRec_levels] >>
     `!psi rho. CL_Model_WellDenotedTy L rho
          (CL_Semantics_BConst_typeAV CL_Term_BConst_emptyRec [0; psi CL_uN])`
       by (drule CL_Model_WellDenotedTy_bconst_type >> simp []) >>
     `!psi rho. L.Mem (CL_SetModel_bval L CL_Term_BConst_emptyRec [0; psi CL_uN])
          (CL_Semantics_interp L rho
            (CL_Semantics_BConst_typeAV CL_Term_BConst_emptyRec [0; psi CL_uN]))`
       by (drule CL_Semantics_bval_mem_type >> simp []) >>
     simp [] >>
     simp (false_rec_simps @ false_name_simps @ false_natop_simps)) >>
  simp false_rec_simps
QED

val false_ind_simps =
  [CL_falseI_def, CL_falseA_def, CL_ConstantInfo_name_def,
   CL_ConstantInfo_toConstantVal_def];
val false_wf_simps =
  [CL_litShapeOk_def, CL_ConstWF_def, CL_IndWF_def, CL_CtorWF_def, CL_RuleWF_def,
   CL_stringName_def, CL_stringOfListName_def, CL_listName_def, CL_listNilName_def,
   CL_listConsName_def, CL_charName_def, CL_charOfNatName_def,
   CL_BasisDSL_prop_def, CL_BasisDSL_pi_def, CL_BasisDSL_cnst_def, CL_BasisDSL_srt_def,
   CL_BasisDSL_bv_def, CL_BasisDSL_u_def, CL_Expr_hasFvar_def,
   CL_Expr_allLevelParamsDefined_def, CL_Level_allParamsDefined_def,
   CL_Expr_looseBVarsBounded_def, CL_Expr_constsResolve_def];

Theorem false_cons_wf[local]:
  !env. CL_EnvWF env ==>
    CL_EnvWF <| consts := CL_falseI :: env.consts; tables := env.tables |>
Proof
  rpt strip_tac >> irule CL_EnvWF_cons >>
  simp (false_ind_simps @ false_name_simps @ false_wf_simps)
QED

Theorem false_cons_find[local]:
  !env. CL_Env_findQ <| consts := CL_falseI :: env.consts; tables := env.tables |>
    CL_falseName = SOME CL_falseI
Proof
  simp [CL_Env_findQ_cons] >> simp false_ind_simps
QED

Theorem falseRec_name_ne[local]:
  CL_ConstantInfo_name CL_falseRecA <> CL_falseName
Proof
  simp (false_rec_simps @ false_name_simps)
QED

Theorem falseRec_type[local]:
  (CL_ConstantInfo_toConstantVal CL_falseRecA).type =
    CL_Expr_forallE
      (CL_Expr_forallE (CL_Expr_const CL_falseName []) (CL_Expr_sort (CL_Level_param CL_uN)))
      (CL_Expr_forallE (CL_Expr_const CL_falseName []) (CL_Expr_app (CL_Expr_bvar 1) (CL_Expr_bvar 0)))
Proof
  simp (false_rec_simps @ false_wf_simps @ [CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def])
QED

Theorem falseRec_cons_wf[local]:
  !env. CL_EnvWF env ==> CL_Env_findQ env CL_falseName = SOME CL_falseI ==>
    CL_EnvWF <| consts := CL_falseRecA :: env.consts; tables := env.tables |>
Proof
  rpt strip_tac >> irule CL_EnvWF_cons >>
  `CL_Env_findQ <| consts := CL_falseRecA :: env.consts; tables := env.tables |>
    CL_falseName = SOME CL_falseI`
    by (simp [CL_Env_findQ_cons, falseRec_name_ne] >>
        `(<|consts := env.consts; tables := env.tables|> : CL_Env) = env`
          by simp [CL_Env_component_equality] >> gvs []) >>
  simp (falseRec_type :: falseRec_levels :: false_wf_simps) >>
  simp (false_rec_simps @ false_name_simps @ false_wf_simps)
QED

(* Lean: ConLeche.Model.declBasisPB_falseK  Model_BasisFalse.lean:192 *)
Theorem CL_Model_declBasisPB_falseK:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env2:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Semantics_BasisInstallRun env (CL_BasisKind_installed CL_BasisKind_falseK) env2 ==>
       CL_Model_CoverStep L env mp env2)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  simp [CL_BasisKind_installed_def, CL_Semantics_BasisInstallRun_def,
        IS_NONE_EQ_NONE] >>
  strip_tac >> gvs [] >>
  `CL_Env_findQ env CL_falseName = NONE`
    by fs false_ind_simps >>
  `CL_EnvWF <| consts := CL_falseI :: env.consts; tables := env.tables |>`
    by (irule false_cons_wf >> fs [CL_Model_EnvModel_def]) >>
  `CL_EnvWF <| consts := CL_falseRecA :: CL_falseI :: env.consts; tables := env.tables |>`
    by (mp_tac (Q.SPEC `<|consts := CL_falseI :: env.consts; tables := env.tables|>`
         falseRec_cons_wf) >> simp [false_cons_find]) >>
  simp [CL_Model_CoverStep_def] >>
  qpat_x_assum `CL_SetTheory L` (fn st => assume_tac st >>
    qspecl_then [`env`, `<|consts := CL_falseI :: env.consts; tables := env.tables|>`,
      `<|consts := CL_falseRecA :: CL_falseI :: env.consts; tables := env.tables|>`,
      `mp`] mp_tac (MATCH_MP CL_Model_CoverTo_trans st)) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`[]`,`[]`,`[]`] mp_tac) >>
  impl_tac >-
    (simp [GSYM CL_Model_CoverStep_def] >> irule CL_Model_extendFalse >> simp []) >>
  impl_tac >-
    (rpt strip_tac >>
     drule CL_Model_extendFalseRec >>
     disch_then (qspecl_then
       [`<|consts := CL_falseI :: env.consts; tables := env.tables|>`, `mp1`] mp_tac) >>
     simp [false_cons_find]) >>
  simp []
QED
