Theory CL_Model_Reading_Levels_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Kernel_Basis CLT_Kernel_Basis_And CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Empty CLT_Kernel_Basis_Eq
  CLT_Kernel_Basis_False CLT_Kernel_Basis_Names CLT_Kernel_Basis_Nat CLT_Kernel_Basis_Quot CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq CLT_Kernel_Level
  CLT_Kernel_MixHash CLT_Kernel_Name CLT_Kernel_NatHash CLT_Kernel_PropRead CLT_Kernel_PropWhen
  CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Model_Rules_IORel CLT_Model_Rules_Inputs
  CLT_Model_Rules_Motive CLT_Prelude CLT_Rules_Rel CLT_Semantics_Interp CLT_Semantics_Sat
  CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_SetModel_Ops CLT_SetModel_Tower
  CLT_SetModel_TupleTower CLT_SetModel_Value CLT_SetTheory_Basic CLT_SetTheory_Core CLT_SetTheory_Derive_Choice
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Natrec CLT_SetTheory_Derive_Omega
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Quot CLT_SetTheory_Derive_Sep
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Tg CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Univ
  CLT_Term_Const CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote_OpenVars CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvPreds
  CLT_Verify_EnvWF CLT_Verify_Inductives_NestedRead CLT_Verify_InferLeaves CLT_Verify_Level CLT_Verify_ProjTele
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_SetTheory_Core_1 CL_Term_Syntax_1 CL_Kernel_Expr_1
  CL_Kernel_Expr_2 CL_Kernel_PropWhen_1 CL_SetTheory_Derive_Empty_1 CL_SetTheory_Derive_Pair_1 CL_Term_Subst_1
  CL_Term_Subst_2 CL_Kernel_ExprOps_1 CL_SetTheory_Derive_Sep_1 CL_Verify_Denote_VClosed_1
  CL_SetTheory_Derive_Universe_1 CL_Verify_InstLevels_1 CL_Verify_Level_1 CL_Verify_Level_2
  CL_Kernel_CoreDefs_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_SetTheory_Derive_Graphs_1
  CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1 CL_Verify_Denote_1 CL_Verify_EnvWF_1
  CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_EnvPreds_1
  CL_SetModel_TupleTower_1 CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Pinned_1 CL_SetModel_Ops_1
  CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1 CL_Semantics_Interp_1 CL_Semantics_Kit_1
  CL_Semantics_WellDenoted_1 CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Model_Reading_Levels_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem level_acval_congr:
  CL_Model_EnvModel L env m /\ CL_Env_findQ env n = SOME ci /\
  (!p. MEM p (CL_ConstantInfo_toConstantVal ci).levelParams ==> psi1 p = psi2 p) ==>
  m n psi1 = m n psi2
Proof
  simp [CL_Model_EnvModel_def] >> metis_tac []
QED

Theorem level_acval_str:
  !L env m. CL_SetTheory L /\ CL_Model_EnvModel L env m /\ CL_strLitSupported env ==>
  (!psi1 psi2.
    m CL_natZeroName (CL_Level_substFn psi1 [] []) = m CL_natZeroName (CL_Level_substFn psi2 [] []) /\
    m CL_natSuccName (CL_Level_substFn psi1 [] []) = m CL_natSuccName (CL_Level_substFn psi2 [] []) /\
    m CL_stringOfListName (CL_Level_substFn psi1 [] []) = m CL_stringOfListName (CL_Level_substFn psi2 [] []) /\
    m CL_charName (CL_Level_substFn psi1 [] []) = m CL_charName (CL_Level_substFn psi2 [] []) /\
    m CL_charOfNatName (CL_Level_substFn psi1 [] []) = m CL_charOfNatName (CL_Level_substFn psi2 [] []) /\
    m CL_listNilName (CL_Level_substFn psi1 (CL_Verify_levelParamsAt env CL_listNilName) [CL_Level_zero]) =
    m CL_listNilName (CL_Level_substFn psi2 (CL_Verify_levelParamsAt env CL_listNilName) [CL_Level_zero]) /\
    m CL_listConsName (CL_Level_substFn psi1 (CL_Verify_levelParamsAt env CL_listConsName) [CL_Level_zero]) =
    m CL_listConsName (CL_Level_substFn psi2 (CL_Verify_levelParamsAt env CL_listConsName) [CL_Level_zero]))
Proof
  rw [CL_strLitSupported_def]
  >- metis_tac [CL_Model_acval_natPair]
  >- metis_tac [CL_Model_acval_natPair]
  >- (qspecl_then [`L`, `env`, `m`, `CL_stringOfListName`, `CL_stringOfListTyOk`] mp_tac
        CL_Model_acval_scalar >> fs [CL_stringOfListTyOk_def, NULL_EQ])
  >- (qspecl_then [`L`, `env`, `m`, `CL_charName`, `CL_charTyOk`] mp_tac
        CL_Model_acval_scalar >> fs [CL_charTyOk_def, NULL_EQ])
  >- (qspecl_then [`L`, `env`, `m`, `CL_charOfNatName`, `CL_charOfNatTyOk`] mp_tac
        CL_Model_acval_scalar >> fs [CL_charOfNatTyOk_def, NULL_EQ])
  >- (qspecl_then [`L`, `env`, `m`, `CL_listNilName`, `CL_listNilTyOk`] mp_tac
        CL_Model_acval_one >> fs [CL_listNilTyOk_def] >>
      impl_tac >- (gen_tac >> Cases_on `(CL_ConstantInfo_toConstantVal ci).levelParams` >> simp [] >>
                   Cases_on `t` >> simp []) >> simp [])
  >- (qspecl_then [`L`, `env`, `m`, `CL_listConsName`, `CL_listConsTyOk`] mp_tac
        CL_Model_acval_one >> fs [CL_listConsTyOk_def] >>
      impl_tac >- (gen_tac >> Cases_on `(CL_ConstantInfo_toConstantVal ci).levelParams` >> simp [] >>
                   Cases_on `t` >> simp []) >> simp [])
QED

(* Lean: ConLeche.Model.denotePInstLevels  Model_Reading_Levels.lean:121 *)
Theorem CL_Model_denotePInstLevels:
  !L env m phi ks us d e.
    CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
    CL_Verify_denote m env phi d (CL_Expr_instantiateLevelParams ks us e) =
    CL_Verify_denote m env (CL_Level_substFn phi ks us) d e
Proof
  rpt gen_tac >> strip_tac >> disch_tac >>
  sg `!m env psi d e. CL_Model_EnvModel L env m ==>
      !phi ks us. psi = CL_Level_substFn phi ks us ==>
      CL_Verify_denote m env phi d (CL_Expr_instantiateLevelParams ks us e) =
      CL_Verify_denote m env psi d e`
  >- (
    ho_match_mp_tac CL_Verify_denote_ind >> rpt conj_tac >>
    rpt strip_tac >>
    fs [CL_Expr_instantiateLevelParams_def, CL_Verify_denote_def,
        GSYM CL_Expr_instantiateLevelParams_instantiate1, CL_Level_eval_subst]
    >~ [`CL_Env_findQ env' n`] >-
      (Cases_on `CL_Env_findQ env' n` >> simp [] >> IF_CASES_TAC >> simp [] >>
       irule level_acval_congr >> metis_tac [CL_Level_substFn_map_subst])
    >~ [`CL_Verify_natLitT _ _ _`] >-
      (IF_CASES_TAC >> simp [] >>
       qspecl_then [`L`, `env'`, `m'`] mp_tac CL_Model_acval_natPair >> fs [] >>
       disch_then (qspecl_then [`CL_Level_substFn phi [] []`,
           `CL_Level_substFn (CL_Level_substFn phi ks us) [] []`] strip_assume_tac) >> simp [])
    >~ [`CL_Verify_charListT _ _ _ _ _ _`] >-
      (IF_CASES_TAC >> simp [] >>
       qspecl_then [`L`, `env'`, `m'`] mp_tac level_acval_str >> fs [] >>
       disch_then (qspecl_then [`phi`, `CL_Level_substFn phi ks us`] strip_assume_tac) >> simp [])
    >> Cases_on `CL_Verify_denote m' env' (CL_Level_substFn phi ks us) d e` >> fs [] >>
       Cases_on `CL_Verify_denote m' env' (CL_Level_substFn phi ks us) d e'` >> fs []) >>
  metis_tac []
QED
