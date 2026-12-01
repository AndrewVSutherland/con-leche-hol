Theory CL_Model_Reading_Levels_1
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
  CL_Semantics_WellDenoted_1 CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem reading_acval_params[local]:
  !L env m n ci psi1 psi2.
    CL_Model_EnvModel L env m /\
    CL_Env_findQ env n = SOME ci /\
    (!p. MEM p (CL_ConstantInfo_toConstantVal ci).levelParams ==> psi1 p = psi2 p) ==>
    m n psi1 = m n psi2
Proof
  rw [CL_Model_EnvModel_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.acval_isEmpty  Model_Reading_Levels.lean:38 *)
Theorem CL_Model_acval_isEmpty:
  !L env m n ci.
    CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
    CL_Env_findQ env n = SOME ci ==>
    ((CL_ConstantInfo_toConstantVal ci):CL_ConstantVal).levelParams = [] ==>
    !psi1 psi2. m n psi1 = m n psi2
Proof
  rpt strip_tac >> irule reading_acval_params >>
  qexistsl_tac [`L`, `ci`, `env`] >> simp []
QED

(* Lean: ConLeche.Model.acval_oneParam  Model_Reading_Levels.lean:48 *)
Theorem CL_Model_acval_oneParam:
  !L env m n ci.
    CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
    CL_Env_findQ env n = SOME ci ==>
    LENGTH ((CL_ConstantInfo_toConstantVal ci):CL_ConstantVal).levelParams = 1 ==>
    !psi1 psi2.
      m n (CL_Level_substFn psi1 ((CL_ConstantInfo_toConstantVal ci):CL_ConstantVal).levelParams [CL_Level_zero]) =
      m n (CL_Level_substFn psi2 ((CL_ConstantInfo_toConstantVal ci):CL_ConstantVal).levelParams [CL_Level_zero])
Proof
  rpt strip_tac >>
  match_mp_tac (Q.SPECL
    [`L`, `env`, `m`, `n`, `ci`,
     `CL_Level_substFn psi1 (CL_ConstantInfo_toConstantVal ci).levelParams [CL_Level_zero]`,
     `CL_Level_substFn psi2 (CL_ConstantInfo_toConstantVal ci).levelParams [CL_Level_zero]`]
    reading_acval_params) >>
  simp [] >>
  Cases_on `(CL_ConstantInfo_toConstantVal ci).levelParams` >>
  gvs [LENGTH_NIL, CL_Level_substFn_def, CL_Level_eval_def]
QED

(* Lean: ConLeche.Model.acval_scalar  Model_Reading_Levels.lean:67 *)
Theorem CL_Model_acval_scalar:
  !L env m nm f.
    CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
    f (CL_Env_findQ env nm) ==> ~f NONE ==>
    (!ci. f (SOME ci) ==> ((CL_ConstantInfo_toConstantVal ci):CL_ConstantVal).levelParams = []) ==>
    !psi1 psi2. m nm psi1 = m nm psi2
Proof
  rpt strip_tac >> Cases_on `CL_Env_findQ env nm` >> gvs [] >>
  mp_tac (Q.SPECL [`L`, `env`, `m`, `nm`, `x`] CL_Model_acval_isEmpty) >>
  simp []
QED

(* Lean: ConLeche.Model.acval_one  Model_Reading_Levels.lean:80 *)
Theorem CL_Model_acval_one:
  !L env m nm f.
    CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
    f (CL_Env_findQ env nm) ==> ~f NONE ==>
    (!ci. f (SOME ci) ==> LENGTH ((CL_ConstantInfo_toConstantVal ci):CL_ConstantVal).levelParams = 1) ==>
    !psi1 psi2.
      m nm (CL_Level_substFn psi1 (CL_Verify_levelParamsAt env nm) [CL_Level_zero]) =
      m nm (CL_Level_substFn psi2 (CL_Verify_levelParamsAt env nm) [CL_Level_zero])
Proof
  rpt strip_tac >> Cases_on `CL_Env_findQ env nm` >> gvs [CL_Verify_levelParamsAt_def] >>
  mp_tac (Q.SPECL [`L`, `env`, `m`, `nm`, `x`] CL_Model_acval_oneParam) >>
  simp []
QED

(* Lean: ConLeche.Model.acval_natPair  Model_Reading_Levels.lean:99 *)
Theorem CL_Model_acval_natPair:
  !L env m.
    CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
    CL_natLitSupported env ==>
    !psi1 psi2.
      m CL_natZeroName psi1 = m CL_natZeroName psi2 /\
      m CL_natSuccName psi1 = m CL_natSuccName psi2
Proof
  rw [CL_natLitSupported_def]
  >- (mp_tac (Q.SPECL [`L`, `env`, `m`, `CL_natZeroName`, `CL_natZeroOk`] CL_Model_acval_scalar) >>
      simp [CL_natZeroOk_def] >>
      impl_tac >- (Cases >> simp [CL_natZeroOk_def, CL_ConstantInfo_toConstantVal_def, NULL_EQ]) >>
      simp [])
  >- (mp_tac (Q.SPECL [`L`, `env`, `m`, `CL_natSuccName`, `CL_natSuccOk`] CL_Model_acval_scalar) >>
      simp [CL_natSuccOk_def] >>
      impl_tac >- (Cases >> simp [CL_natSuccOk_def, CL_ConstantInfo_toConstantVal_def, NULL_EQ]) >>
      simp [])
QED
