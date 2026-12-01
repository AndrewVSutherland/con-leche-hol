Theory CL_Verify_LooseBVar_1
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
  CL_Kernel_ExprOps_1 CL_Kernel_CoreDefs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.hasLooseBVar_eq_false_of_bound  Verify_LooseBVar.lean:18 *)
Theorem CL_Expr_hasLooseBVar_eq_false_of_bound:
  !e i. CL_Expr_bvarBound e <= i ==> ~CL_Expr_hasLooseBVar i e
Proof
  Induct >> simp [CL_Expr_bvarBound_def, CL_Expr_hasLooseBVar_def, MAX_LE] >>
  rpt strip_tac >> first_x_assum irule >> intLib.ARITH_TAC
QED

(* Lean: ConLeche.Expr.hasLooseBVarB_eq  Verify_LooseBVar.lean:53 *)
Theorem CL_Expr_hasLooseBVarB_eq:
  !i e. CL_Expr_hasLooseBVarB i e = CL_Expr_hasLooseBVar i e
Proof
  `!e i. CL_Expr_hasLooseBVarB i e = CL_Expr_hasLooseBVar i e` suffices_by metis_tac [] >>
  Induct >> rpt gen_tac >> ONCE_REWRITE_TAC [CL_Expr_hasLooseBVarB_def] >>
  PURE_REWRITE_TAC [CL_Expr_bvarB_eq, CL_Expr_case_def] >>
  TRY IF_CASES_TAC >>
  TRY (first_assum (mp_tac o MATCH_MP (SPEC_ALL CL_Expr_hasLooseBVar_eq_false_of_bound)) >> simp []) >>
  simp [CL_Expr_hasLooseBVar_def]
QED

(* Lean: ConLeche.Expr.hasLooseBVar_eq_false_of_bounded  Verify_LooseBVar.lean:99 *)
Theorem CL_Expr_hasLooseBVar_eq_false_of_bounded:
  !e k j. CL_Expr_looseBVarsBounded k e ==> k <= j ==> ~CL_Expr_hasLooseBVar j e
Proof
  Induct >> rw [CL_Expr_looseBVarsBounded_def, CL_Expr_hasLooseBVar_def] >>
  TRY (first_x_assum irule >> first_assum (irule_at Any) >>
       fs [LE_ADD_RCANCEL]) >> intLib.ARITH_TAC
QED

(* Lean: ConLeche.Expr.looseBVarsBounded_of_not_hasLooseBVar  Verify_LooseBVar.lean:135 *)
Theorem CL_Expr_looseBVarsBounded_of_not_hasLooseBVar:
  !e k. CL_Expr_looseBVarsBounded (k + 1) e ==> ~CL_Expr_hasLooseBVar k e ==>
        CL_Expr_looseBVarsBounded k e
Proof
  Induct >> rw [CL_Expr_looseBVarsBounded_def, CL_Expr_hasLooseBVar_def] >>
  TRY intLib.ARITH_TAC >> metis_tac []
QED

(* Lean: ConLeche.Expr.hasLooseBVar_instantiate1_lt  Verify_LooseBVar.lean:176 *)
Theorem CL_Expr_hasLooseBVar_instantiate1_lt:
  !v. CL_Expr_looseBVarsBounded 0 v ==>
      !e i j. j < i ==>
              (CL_Expr_hasLooseBVar j (CL_Expr_instantiate1 e v i) = CL_Expr_hasLooseBVar j e)
Proof
  rpt gen_tac >> strip_tac >>
  `!j. ~CL_Expr_hasLooseBVar j v` by
    metis_tac [CL_Expr_hasLooseBVar_eq_false_of_bounded, ZERO_LESS_EQ] >>
  Induct >> rpt gen_tac >> disch_tac >>
  simp [CL_Expr_instantiate1_def, CL_Expr_hasLooseBVar_def, LT_ADD_RCANCEL] >>
  rpt (IF_CASES_TAC >> simp [CL_Expr_hasLooseBVar_def]) >> intLib.ARITH_TAC
QED

(* Lean: ConLeche.Expr.hasLooseBVar_instantiateLevelParams  Verify_LooseBVar.lean:215 *)
Theorem CL_Expr_hasLooseBVar_instantiateLevelParams:
  !ks us e j. CL_Expr_hasLooseBVar j (CL_Expr_instantiateLevelParams ks us e) =
              CL_Expr_hasLooseBVar j e
Proof
  gen_tac >> gen_tac >> Induct >>
  simp [CL_Expr_instantiateLevelParams_def, CL_Expr_hasLooseBVar_def]
QED
