Theory CL_Verify_InstLevels_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_Kernel_Expr_1 CL_Kernel_Expr_2 CL_Kernel_PropWhen_1
  CL_Kernel_ExprOps_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.hasFvar_instantiateLevelParams  Verify_InstLevels.lean:33 *)
Theorem CL_Expr_hasFvar_instantiateLevelParams:
  !ks us e.
    CL_Expr_hasFvar (CL_Expr_instantiateLevelParams ks us e) = CL_Expr_hasFvar e
Proof
  rpt gen_tac >> Induct_on `e` >>
  simp [CL_Expr_instantiateLevelParams_def, CL_Expr_hasFvar_def]
QED

(* Lean: ConLeche.Expr.looseBVarsBounded_instantiateLevelParams  Verify_InstLevels.lean:39 *)
Theorem CL_Expr_looseBVarsBounded_instantiateLevelParams:
  !ks us e k.
    CL_Expr_looseBVarsBounded k (CL_Expr_instantiateLevelParams ks us e) =
    CL_Expr_looseBVarsBounded k e
Proof
  gen_tac >> gen_tac >> Induct_on `e` >>
  simp [CL_Expr_instantiateLevelParams_def, CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.Expr.stripPis_instantiateLevelParams_isSome  Verify_InstLevels.lean:46 *)
Theorem CL_Expr_stripPis_instantiateLevelParams_isSome:
  !ks us k e.
    IS_SOME (CL_Expr_stripPis k e) ==>
    IS_SOME (CL_Expr_stripPis k (CL_Expr_instantiateLevelParams ks us e))
Proof
  gen_tac >> gen_tac >> Induct_on `k` >- simp [CL_Expr_stripPis_def] >>
  Cases_on `e` >>
  simp [CL_Expr_instantiateLevelParams_def, CL_Expr_stripPis_def, IS_SOME_MAP]
QED

(* Lean: ConLeche.Expr.stripPis_instantiateLevelParams  Verify_InstLevels.lean:62 *)
Theorem CL_Expr_stripPis_instantiateLevelParams:
  !ks us k e.
    CL_Expr_stripPis k (CL_Expr_instantiateLevelParams ks us e) =
    OPTION_MAP (\p. (MAP (CL_Expr_instantiateLevelParams ks us) (FST p),
                     CL_Expr_instantiateLevelParams ks us (SND p)))
      (CL_Expr_stripPis k e)
Proof
  gen_tac >> gen_tac >> Induct_on `k` >- simp [CL_Expr_stripPis_def] >>
  Cases_on `e` >>
  simp [CL_Expr_instantiateLevelParams_def, CL_Expr_stripPis_def, OPTION_MAP_COMPOSE] >>
  irule OPTION_MAP_CONG >> simp [] >> Cases >> simp [o_DEF]
QED

(* Lean: ConLeche.Expr.getAppArgs_instantiateLevelParams  Verify_InstLevels.lean:75 *)
Theorem CL_Expr_getAppArgs_instantiateLevelParams:
  !ks us e.
    CL_Expr_getAppArgs (CL_Expr_instantiateLevelParams ks us e) =
    MAP (CL_Expr_instantiateLevelParams ks us) (CL_Expr_getAppArgs e)
Proof
  gen_tac >> gen_tac >> Induct_on `e` >>
  simp [CL_Expr_instantiateLevelParams_def, CL_Expr_getAppArgs_def, MAP_APPEND]
QED

(* Lean: ConLeche.Expr.getAppFn_instantiateLevelParams  Verify_InstLevels.lean:97 *)
Theorem CL_Expr_getAppFn_instantiateLevelParams:
  !ks us e.
    CL_Expr_getAppFn (CL_Expr_instantiateLevelParams ks us e) =
    CL_Expr_instantiateLevelParams ks us (CL_Expr_getAppFn e)
Proof
  gen_tac >> gen_tac >> Induct_on `e` >>
  simp [CL_Expr_instantiateLevelParams_def, CL_Expr_getAppFn_def]
QED

(* Lean: ConLeche.Expr.instantiateLevelParams_instantiate1  Verify_InstLevels.lean:108 *)
Theorem CL_Expr_instantiateLevelParams_instantiate1:
  !ks us d ty e k.
    CL_Expr_instantiateLevelParams ks us (CL_Expr_instantiate1 e (CL_Expr_fvar d ty) k) =
    CL_Expr_instantiate1 (CL_Expr_instantiateLevelParams ks us e)
      (CL_Expr_fvar d (CL_Expr_instantiateLevelParams ks us ty)) k
Proof
  gen_tac >> gen_tac >> gen_tac >> gen_tac >> Induct_on `e` >>
  simp [CL_Expr_instantiateLevelParams_def, CL_Expr_instantiate1_def] >>
  rpt gen_tac >> Cases_on `n = k` >> Cases_on `n > k` >>
  simp [CL_Expr_instantiateLevelParams_def]
QED
