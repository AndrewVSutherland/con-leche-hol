Theory CL3_Model_BasisEq_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_PropWhen CL_Verify_Denote_1 CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Basis_Names
  CLT_Kernel_Basis_Builder CLT_SetTheory_Derive_Pt CL_Verify_Denote_Lemmas_1 CLT_Kernel_Basis_Eq
  CLT_Kernel_CoreDefs CLT_Kernel_Name CLT_Verify_Inductives_NestedRead CLT_Semantics_Interp CLT_Kernel_ExprOps
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT3_Kernel_Inductives_StructParts
  CLT_Semantics_Tower_TowerKit CLT_Kernel_Level CLT_Semantics_Sat CLT_SetTheory_Core CLT_Verify_EnvPreds
  CLT_Model_Env_EnvModel CLT3_Kernel_Env CLT_Verify_EnvWF CLT_Verify_Denote CL3_Model_Cover_1 CL3_Model_Cover_2
  CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_EnvPreds_1 CL3_Kernel_PropWhen_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Semantics_Decl_1 CL3_Semantics_EqTower_1 CL3_Model_BasisLfp_1 CL3_Model_BasisLfp_2 CL3_Model_BasisLfp_3
  CL3_Model_BasisLfp_4 CL3_Model_BasisLfp_5 CL3_Model_BasisLfp_6 CL3_Model_BasisLfp_7 CL3_Model_BasisLfp_8
  CL3_Model_BasisLfp_9 CL3_Model_BasisLfp_10 CL3_Model_BasisLfp_11 CL3_Model_BasisLfp_12 CL3_Model_BasisLfp_13
  CL3_Model_BasisLfp_14 CL3_Model_BasisLfp_15 CL3_Model_BasisLfp_16 CL3_Semantics_Inductives_FieldsEqOn_1
  CL3_Model_EqTower_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Semantics_BasisRules_1
  CL3_Model_BasisEq_1 CL3_Model_BasisEq_2 CL3_Model_BasisEq_3 CL3_Model_BasisEq_4 CL3_Model_BasisEq_5
  CL3_Model_BasisEq_6 CL3_Model_BasisEq_7 CL3_Model_BasisEq_8 CL3_Model_BasisEq_9 CL3_Model_BasisEq_10
  CL3_Model_BasisEq_11 CL3_Model_BasisEq_12
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem basisEq_names:
  CL_ConstantInfo_name CL_eqI = CL_eqName /\
  CL_ConstantInfo_name CL_eqReflA = CL_eqReflName /\
  CL_eqName <> CL_eqReflName /\
  CL_eqName <> CL_ConstantInfo_name CL_eqRecA /\
  CL_eqReflName <> CL_ConstantInfo_name CL_eqRecA
Proof
  EVAL_TAC
QED

Theorem basisEq_refl_type:
  (CL_ConstantInfo_toConstantVal CL_eqReflA).type =
  CL_Expr_forallE (CL_Expr_sort (CL_Level_param CL_uN))
    (CL_Expr_forallE (CL_Expr_bvar 0)
      (CL_Expr_mkAppN (CL_Expr_const CL_eqName [CL_Level_param CL_uN])
        [CL_Expr_bvar 1; CL_Expr_bvar 0; CL_Expr_bvar 0]))
Proof
  EVAL_TAC
QED

val eq_ci_defs = [CL_eqI_def, CL_eqA_def, CL_eqReflA_def, CL_eqRecA_def,
  CL_ConstantInfo_toConstantVal_def];

Theorem basisEq_wf1:
  CL_EnvWF env ==>
  CL_EnvWF <| consts := CL_eqI :: env.consts; tables := env.tables |>
Proof
  strip_tac >> irule CL_EnvWF_cons >> simp [] >>
  simp (eq_ci_defs @ [CL_ConstWF_def, CL_IndWF_def, CL_CtorWF_def, CL_RuleWF_def]) >>
  EVAL_TAC
QED

Theorem basisEq_wf2:
  CL_EnvWF <| consts := CL_eqI :: env.consts; tables := env.tables |> ==>
  CL_EnvWF <| consts := CL_eqReflA :: CL_eqI :: env.consts; tables := env.tables |>
Proof
  strip_tac >>
  irule (SIMP_RULE (srw_ss()) [] (Q.SPECL
    [‘CL_eqReflA’, ‘<| consts := CL_eqI :: env.consts; tables := env.tables |>’] CL_EnvWF_cons)) >> simp [] >>
  simp (eq_ci_defs @ [CL_ConstWF_def, CL_IndWF_def, CL_CtorWF_def, CL_RuleWF_def]) >>
  EVAL_TAC >> simp []
QED

Theorem basisEq_wf3:
  CL_EnvWF <| consts := CL_eqReflA :: CL_eqI :: env.consts; tables := env.tables |> ==>
  CL_EnvWF <| consts := CL_eqRecA :: CL_eqReflA :: CL_eqI :: env.consts; tables := env.tables |>
Proof
  strip_tac >>
  irule (SIMP_RULE (srw_ss()) [] (Q.SPECL
    [‘CL_eqRecA’, ‘<| consts := CL_eqReflA :: CL_eqI :: env.consts; tables := env.tables |>’] CL_EnvWF_cons)) >> simp [] >>
  ‘CL_RuleWF CL_eqRecA’ by (irule CL_ruleWF_of_recRulesBindB >> EVAL_TAC) >>
  simp (eq_ci_defs @ [CL_ConstWF_def, CL_IndWF_def, CL_CtorWF_def]) >>
  EVAL_TAC >> simp []
QED

Theorem basisEq_pin_views:
  CL_eqI = CL_ConstantInfo_indInfo (CL_ConstantInfo_toConstantVal CL_eqI)
     <| eta := F; all := [CL_eqName]; nparams := 2; nIdx := 1;
        ctors := [CL_eqReflName]; neverZero := F |> /\
  CL_eqReflA = CL_ConstantInfo_ctorInfo (CL_ConstantInfo_toConstantVal CL_eqReflA) 2 0 CL_eqName
Proof
  EVAL_TAC
QED

Theorem basisEq_refl_params:
  !ac env psi ds body.
    CL_Verify_denote ac env psi 0 (CL_ConstantInfo_toConstantVal CL_eqReflA).type =
      SOME (CL_Semantics_mkPisAV ds body) ==>
    2 <= LENGTH ds ==>
    TAKE 2 ds = [CL_Term_Term_sort (psi CL_uN); CL_Term_Term_bvar 0]
Proof
  rpt gen_tac >> Cases_on ‘ds’ >> simp [] >> Cases_on ‘t’ >>
  simp [basisEq_refl_type, CL_Expr_mkAppN_def, CL_Semantics_mkPisAV_def] >>
  disch_then (strip_assume_tac o MATCH_MP CL_Verify_denote_forallE_inv) >>
  qpat_x_assum ‘CL_Verify_denote _ _ _ _ (CL_Expr_instantiate1 _ _ _) = SOME _’ mp_tac >>
  simp [CL_Expr_instantiate1_def] >>
  disch_then (strip_assume_tac o MATCH_MP CL_Verify_denote_forallE_inv) >>
  gs [CL_Verify_denote_sort,
    CL_Verify_denote_fvar, CL_Level_eval_def]
QED

Theorem basisEq_ctorReads:
  !L ac env.
    CL_Env_findQ env CL_eqName = SOME CL_eqI ==>
    CL_Env_findQ env CL_eqReflName = SOME CL_eqReflA ==>
    CL_Model_LfpCtorReads L ac env (CL_Model_eqLfp L CL_eqName CL_eqReflName (\psi. psi CL_uN))
Proof
  rpt strip_tac >>
  simp [CL_Model_LfpCtorReads_def, CL_Model_LfpDatum_member_def,
    CL_Model_eqLfp_def, CL_List_getD_def, CL_Option_getD_def, oEL_def, GSYM (CONJUNCT1 basisEq_pin_views), GSYM (CONJUNCT2 basisEq_pin_views)] >>
  qexistsl_tac [‘CL_ConstantInfo_toConstantVal CL_eqReflA’, ‘2’, ‘0’, ‘CL_eqName’] >>
  simp [GSYM (CONJUNCT1 basisEq_pin_views), GSYM (CONJUNCT2 basisEq_pin_views)] >>
  conj_tac >- EVAL_TAC >>
  conj_tac >- (qexistsl_tac [‘CL_ConstantInfo_toConstantVal CL_eqI’,
    ‘<| eta := F; all := [CL_eqName]; nparams := 2; nIdx := 1;
       ctors := [CL_eqReflName]; neverZero := F |>’] >>
    simp [GSYM (CONJUNCT1 basisEq_pin_views)] >> EVAL_TAC) >>
  conj_tac >- (rpt strip_tac >> imp_res_tac basisEq_refl_params >> fs []) >>
  qexists_tac ‘CL_Expr_app (CL_Expr_fvar 2 (CL_Expr_sort CL_Level_zero))
      (CL_Expr_fvar 1 (CL_Expr_sort CL_Level_zero))’ >>
  simp [CL_Expr_nestOcc_def, CL_Verify_denote_app, CL_Verify_denote_fvar,
    CL_Semantics_mkPisAV_def, CL_Term_Term_mkAppN_def, CL_Semantics_FieldsEqOn_def] >> EVAL_TAC
QED

Theorem basisEq_ctorEntry:
  CL_Model_ctorEntry CL_eqName CL_eqReflA =
    SOME (CL_ConstantInfo_toConstantVal CL_eqReflA, 2, 0)
Proof
  EVAL_TAC
QED

Theorem basisEq_own:
  !L env.
    CL_Env_findQ env CL_eqName = SOME CL_eqI ==>
    CL_Env_findQ env CL_eqReflName = SOME CL_eqReflA ==>
    CL_Model_LfpOwn env (CL_Model_eqLfp L CL_eqName CL_eqReflName (\psi. psi CL_uN))
Proof
  rpt strip_tac >> irule CL_Model_lfpOwn_one >>
  simp [CL_Model_eqLfp_def, CL_Model_LfpDatum_member_def,
    CL_List_getD_def, CL_Option_getD_def, oEL_def] >>
  qexistsl_tac [‘<| eta := F; all := [CL_eqName]; nparams := 2; nIdx := 1;
        ctors := [CL_eqReflName]; neverZero := F |>’,
    ‘CL_ConstantInfo_toConstantVal CL_eqI’] >>
  simp [CL_List_filterMap_def, CL_Model_ctorLook_def, basisEq_ctorEntry,
    CL_Model_nestPick_def, GSYM (CONJUNCT1 basisEq_pin_views),
    GSYM (CONJUNCT2 basisEq_pin_views)] >>
  conj_tac >- (qexistsl_tac [‘[CL_Expr_sort (CL_Level_param CL_uN); CL_Expr_bvar 0]’,
    ‘[CL_Expr_bvar 1; CL_Expr_bvar 0; CL_Expr_bvar 0]’] >> EVAL_TAC) >>
  conj_tac >- (qexists_tac ‘CL_eqName’ >> simp [GSYM (CONJUNCT2 basisEq_pin_views)]) >>
  EVAL_TAC
QED

Theorem basisEq_add:
  CL_Model_EnvModelM L env ac blocks /\
  CL_Model_LfpClause L ac DD /\ CL_Model_LfpStored L env DD /\
  CL_Model_LfpReads L ac env DD /\ CL_Model_LfpCtorReads L ac env DD /\
  CL_Model_LfpCaps L env DD ==>
  CL_Model_EnvModelM L env ac (DD :: blocks)
Proof
  simp [CL_Model_EnvModelM_def] >> rw [] >> metis_tac []
QED

(* Lean: ConLeche.Model.declBasisPB_eqK  Model_BasisEq.lean:1359 *)
Theorem CL_Model_declBasisPB_eqK:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env1:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Semantics_BasisInstallRun env (CL_BasisKind_installed CL_BasisKind_eqK) env1 ==>
       (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          (CL_Model_EnvModel L env1 (FST mp') /\ CL_Model_EnvModelM L env1 (FST mp') (SND mp')) /\
          CL_Model_CoverRel L env env1 (FST mp) (FST mp') /\
          (CL_Model_LfpCover L env (SND mp) [] ==> CL_Model_LfpCover L env1 (SND mp') []) /\
          (!(psi:CL_Name -> num). FST mp' CL_eqName psi = CL_Semantics_eqValT psi) /\
          (!(psi:CL_Name -> num). FST mp' CL_eqReflName psi = CL_Semantics_eqReflValT psi)))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  simp [CL_BasisKind_installed_def, CL_Semantics_BasisInstallRun_def,
    IS_NONE_EQ_NONE, basisEq_names] >> strip_tac >>
  qabbrev_tac ‘e1 = <| consts := CL_eqI :: env.consts; tables := env.tables |>’ >>
  qabbrev_tac ‘e2 = <| consts := CL_eqReflA :: CL_eqI :: env.consts; tables := env.tables |>’ >>
  qabbrev_tac ‘e3 = <| consts := CL_eqRecA :: CL_eqReflA :: CL_eqI :: env.consts; tables := env.tables |>’ >>
  ‘CL_EnvWF e1’ by (simp [Abbr ‘e1’] >> irule basisEq_wf1 >> fs [CL_Model_EnvModel_def]) >>
  qspecl_then [‘L’] mp_tac CL_Model_extendEq >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [‘env’, ‘mp’] mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >> impl_tac >- fs [Abbr ‘e1’] >>
  disch_then (qx_choose_then ‘mp1’ strip_assume_tac) >>
  ‘!psi. FST mp1 CL_eqName psi = CL_Semantics_eqValT psi’ by
    fs [basisEq_names, CL_Verify_acvalWith_self] >>
  ‘CL_Env_findQ e1 CL_eqName = SOME CL_eqI’ by
    (simp [Abbr ‘e1’, CL_Env_findQ_cons, basisEq_names]) >>
  ‘CL_EnvWF e2’ by (fs [Abbr ‘e1’, Abbr ‘e2’, basisEq_wf2]) >>
  qspecl_then [‘L’] mp_tac CL_Model_extendEqRefl >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [‘e1’, ‘mp1’] mp_tac) >>
  rpt (impl_tac >- fs [Abbr ‘e1’, Abbr ‘e2’, basisEq_names]) >>
  disch_then (qx_choose_then ‘mp2’ strip_assume_tac) >>
  ‘CL_Env_findQ e2 CL_eqName = SOME CL_eqI /\ CL_Env_findQ e2 CL_eqReflName = SOME CL_eqReflA’ by
    (simp [Abbr ‘e2’, CL_Env_findQ_cons, basisEq_names] >> metis_tac [basisEq_names]) >>
  ‘!psi. FST mp2 CL_eqName psi = CL_Semantics_eqValT psi’ by
    fs [basisEq_names, CL_Verify_acvalWith_ne, CL_Verify_acvalWith_self] >>
  ‘!psi. FST mp2 CL_eqReflName psi = CL_Semantics_eqReflValT psi’ by
    fs [basisEq_names, CL_Verify_acvalWith_self] >>
  qabbrev_tac ‘DD = CL_Model_eqLfp L CL_eqName CL_eqReflName (\psi. psi CL_uN)’ >>
  ‘CL_Model_LfpClause L (FST mp2) DD’ by
    (simp [Abbr ‘DD’] >> irule CL_Model_eqLfp_clause >>
     simp [basisEq_names, CL_Verify_acvalWith_ne, CL_Verify_acvalWith_self,
       CL_Model_eqValT_app3, CL_Model_eqReflValT_interp]) >>
  ‘CL_Model_LfpCtorReads L (FST mp2) e2 DD’ by (simp [Abbr ‘DD’] >> irule basisEq_ctorReads >> simp []) >>
  ‘CL_Model_LfpStored L e2 DD’ by
    (simp [Abbr ‘DD’] >> irule CL_Model_eqLfp_stored >>
     simp [] >> conj_tac
     >- (qexistsl_tac [‘CL_ConstantInfo_toConstantVal CL_eqI’,
          ‘<| eta := F; all := [CL_eqName]; nparams := 2; nIdx := 1;
             ctors := [CL_eqReflName]; neverZero := F |>’] >>
         simp [GSYM (CONJUNCT1 basisEq_pin_views)]) >>
     qexistsl_tac [‘CL_ConstantInfo_toConstantVal CL_eqReflA’, ‘2’, ‘0’, ‘CL_eqName’] >>
     simp [GSYM (CONJUNCT2 basisEq_pin_views)]) >>
  ‘CL_Model_LfpReads L (FST mp2) e2 DD’ by
    (simp [Abbr ‘DD’] >> irule CL_Model_eqLfp_reads >> simp [] >>
     qexistsl_tac [‘<| eta := F; all := [CL_eqName]; nparams := 2; nIdx := 1;
          ctors := [CL_eqReflName]; neverZero := F |>’,
       ‘CL_ConstantInfo_toConstantVal CL_eqI’] >>
     simp [GSYM (CONJUNCT1 basisEq_pin_views), CL_Model_denote_eqA_type, CL_Model_eqTy_def]) >>
  ‘CL_Model_LfpCaps L e2 DD’ by
    (simp [Abbr ‘DD’] >> irule CL_Model_eqLfp_caps >> simp [] >> conj_tac
     >- (qexistsl_tac [‘CL_ConstantInfo_toConstantVal CL_eqReflA’, ‘2’, ‘0’, ‘CL_eqName’] >>
         simp [GSYM (CONJUNCT2 basisEq_pin_views)] >>
         qexistsl_tac [‘[CL_Expr_sort (CL_Level_param CL_uN); CL_Expr_bvar 0]’,
           ‘[CL_Expr_bvar 0]’] >> EVAL_TAC) >>
     qexistsl_tac [‘<| eta := F; all := [CL_eqName]; nparams := 2; nIdx := 1;
          ctors := [CL_eqReflName]; neverZero := F |>’,
       ‘CL_ConstantInfo_toConstantVal CL_eqI’] >>
     simp [GSYM (CONJUNCT1 basisEq_pin_views)] >> EVAL_TAC >> simp []) >>
  qabbrev_tac ‘mp2' = CL_Model_EnvModelM_addLfp L e2 mp2 DD’ >>
  ‘FST mp2' = FST mp2’ by simp [Abbr ‘mp2'’, CL_Model_EnvModelM_addLfp_def] >>
  ‘CL_Model_EnvModel L e2 (FST mp2') /\ CL_Model_EnvModelM L e2 (FST mp2') (SND mp2')’ by
    (fs [Abbr ‘e1’, Abbr ‘e2’, Abbr ‘mp2'’, CL_Model_EnvModelM_addLfp_def] >>
     gs [] >> irule basisEq_add >> gs []) >>
  ‘CL_EnvWF e3’ by fs [Abbr ‘e1’, Abbr ‘e2’, Abbr ‘e3’, basisEq_wf3] >>
  qspecl_then [‘L’] mp_tac CL_Model_extendEqRec >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [‘e2’, ‘mp2'’] mp_tac) >>
  rpt (impl_tac >- (fs [Abbr ‘e2’, Abbr ‘e3’, basisEq_names,
    CL_Verify_acvalWith_ne, CL_Verify_acvalWith_self] >> gs [])) >>
  disch_then (qspec_then ‘[]’ (qx_choose_then ‘mp3’ strip_assume_tac)) >>
  ‘CL_Model_CoverRel L env e2 (FST mp) (FST mp2)’ by
    (qspec_then ‘L’ mp_tac CL_Model_CoverRel_trans >> impl_tac >- simp [] >>
     disch_then (qspecl_then [‘env’, ‘e1’, ‘e2’, ‘mp’] mp_tac) >> impl_tac >- simp [] >>
     disch_then (qspec_then ‘mp1’ mp_tac) >> impl_tac >- fs [Abbr ‘e1’] >>
     disch_then (qspec_then ‘mp2’ mp_tac) >> fs [Abbr ‘e1’, Abbr ‘e2’] >> gs []) >>
  ‘CL_Model_CoverRel L env e3 (FST mp) (FST mp3)’ by
    (qspec_then ‘L’ mp_tac CL_Model_CoverRel_trans >> impl_tac >- simp [] >>
     disch_then (qspecl_then [‘env’, ‘e2’, ‘e3’, ‘mp’] mp_tac) >> impl_tac >- simp [] >>
     disch_then (qspec_then ‘mp2'’ mp_tac) >> impl_tac >- simp [] >>
     disch_then (qspec_then ‘mp3’ mp_tac) >> fs [Abbr ‘e2’, Abbr ‘e3’] >> gs []) >>
  ‘CL_Model_LfpCover L env (SND mp) [] ==> CL_Model_LfpCover L e2 (SND mp2') []’ by
    (strip_tac >> simp [Abbr ‘mp2'’] >>
     qspecl_then [‘L’] mp_tac CL_Model_LfpCover_addLfp_to >> impl_tac >- simp [] >>
     disch_then (qspecl_then [‘e2’, ‘mp2’] mp_tac) >>
     impl_tac >- (fs [Abbr ‘e1’, Abbr ‘e2’] >> gs []) >>
     disch_then (qspecl_then [‘[CL_eqName]’, ‘[]’] mp_tac) >>
     impl_tac >- (fs [Abbr ‘e1’, Abbr ‘e2’] >> gs []) >>
     ‘CL_Model_LfpOwn e2 DD’ by (simp [Abbr ‘DD’] >> irule basisEq_own >> simp []) >>
     disch_then (qspec_then ‘DD’ mp_tac) >> rpt (impl_tac >- simp []) >>
     fs [Abbr ‘DD’, CL_Model_eqLfp_def, CL_Model_LfpDatum_member_def,
       CL_List_getD_def, CL_Option_getD_def, oEL_def] >>
     impl_tac >- (ONCE_REWRITE_TAC [CONJUNCT1 basisEq_pin_views] >> simp []) >> simp []) >>
  qexists_tac ‘mp3’ >>
  fs [Abbr ‘e2’, Abbr ‘e3’, basisEq_names, CL_Verify_acvalWith_ne,
    CL_Verify_acvalWith_self] >> gs []
QED
