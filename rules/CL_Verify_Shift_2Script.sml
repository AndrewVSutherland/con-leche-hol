Theory CL_Verify_Shift_2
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
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_Kernel_Expr_1 CL_Kernel_Expr_2 CL_Kernel_ExprOps_1
  CL_Verify_Shift_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.fvarLeaves_lt_of_wscoped  Verify_Shift.lean:521 *)
Theorem CL_Expr_fvarLeaves_lt_of_wscoped:
  !e d. CL_Expr_WScoped d e ==> !l. MEM l (CL_Expr_fvarLeaves e) ==> FST l < d
Proof
  Induct_on `e` >>
  rw[CL_Expr_WScoped_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> simp[] >>
  metis_tac[LESS_TRANS]
QED

(* Lean: ConLeche.Expr.looseBVarsBounded_mono  Verify_Shift.lean:674 *)
Theorem CL_Expr_looseBVarsBounded_mono:
  !k k'. k <= k' ==> !e. CL_Expr_looseBVarsBounded k e ==> CL_Expr_looseBVarsBounded k' e
Proof
  qsuff_tac `!e k k'. k <= k' ==> CL_Expr_looseBVarsBounded k e ==>
                        CL_Expr_looseBVarsBounded k' e`
  >- metis_tac[] >>
  Induct_on `e` >> rw[CL_Expr_looseBVarsBounded_def] >>
  metis_tac[LESS_LESS_EQ_TRANS, arithmeticTheory.LESS_EQ_MONO_ADD_EQ]
QED

(* Lean: ConLeche.Expr.looseBVarsBounded_instantiate1_gen  Verify_Shift.lean:701 *)
Theorem CL_Expr_looseBVarsBounded_instantiate1_gen:
  !a. CL_Expr_looseBVarsBounded 0 a ==> !e k. CL_Expr_looseBVarsBounded (k + 1) e ==>
    CL_Expr_looseBVarsBounded k (CL_Expr_instantiate1 e a k)
Proof
  gen_tac >> disch_tac >> Induct_on `e` >>
  simp[CL_Expr_instantiate1_def, CL_Expr_looseBVarsBounded_def] >>
  rpt strip_tac >> IF_CASES_TAC
  >- metis_tac[CL_Expr_looseBVarsBounded_mono, ZERO_LESS_EQ] >>
  fs[CL_Expr_looseBVarsBounded_def] >> numLib.DECIDE_TAC
QED
