Theory CL_Verify_Denote_OpenRevDenote_1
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
  CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Verify_Subst_1 CL_Verify_Subst_2 CL_Verify_Denote_OpenVars_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.openRev_fvarsBelow  Verify_Denote_OpenRevDenote.lean:20 *)
Theorem CL_Verify_openRev_fvarsBelow:
  !e d. CL_Expr_fvarsBelow d e ==>
    !n. CL_Expr_fvarsBelow (d + n) (CL_Verify_openRev d n e)
Proof
  rpt gen_tac >> strip_tac >> Induct_on `n` >>
  simp [CL_Verify_openRev_def, ADD_CLAUSES, GSYM ADD1] >>
  irule CL_Expr_fvarsBelow_instantiate1_gen >>
  simp [CL_Expr_fvarsBelow_def] >>
  irule CL_Expr_fvarsBelow_mono >> qexists_tac `d + n` >> simp []
QED

(* Lean: ConLeche.Verify.bounded_instantiate1_le  Verify_Denote_OpenRevDenote.lean:35 *)
Theorem CL_Verify_bounded_instantiate1_le:
  !a. CL_Expr_looseBVarsBounded 0 a ==>
    !e k m. k <= m ==> CL_Expr_looseBVarsBounded (m + 1) e ==>
      CL_Expr_looseBVarsBounded m (CL_Expr_instantiate1 e a k)
Proof
  gen_tac >> strip_tac >> Induct >>
  simp [CL_Expr_instantiate1_def, CL_Expr_looseBVarsBounded_def] >>
  rpt strip_tac >>
  TRY (first_x_assum irule >> simp [] >> NO_TAC) >>
  COND_CASES_TAC >> simp [CL_Expr_looseBVarsBounded_def] >-
    (irule CL_Expr_looseBVarsBounded_mono >> qexists_tac `0` >> simp []) >>
  COND_CASES_TAC >> simp [CL_Expr_looseBVarsBounded_def] >> decide_tac
QED

(* Lean: ConLeche.Verify.openRev_bounded  Verify_Denote_OpenRevDenote.lean:84 *)
Theorem CL_Verify_openRev_bounded:
  !e d n m. CL_Expr_looseBVarsBounded (n + m) e ==>
    CL_Expr_looseBVarsBounded m (CL_Verify_openRev d n e)
Proof
  gen_tac >> gen_tac >> Induct_on `n` >>
  simp [CL_Verify_openRev_def, ADD_CLAUSES] >>
  rpt strip_tac >> irule CL_Verify_bounded_instantiate1_le >>
  simp [CL_Expr_looseBVarsBounded_def] >>
  first_x_assum irule >> fs [ADD_CLAUSES, GSYM ADD1, ADD_COMM]
QED

(* Lean: ConLeche.Verify.openRev_WScoped  Verify_Denote_OpenRevDenote.lean:108 *)
Theorem CL_Verify_openRev_WScoped:
  !e d. CL_Expr_WScoped d e ==>
    !n. CL_Expr_WScoped (d + n) (CL_Verify_openRev d n e)
Proof
  rpt gen_tac >> strip_tac >> Induct_on `n` >>
  simp [CL_Verify_openRev_def, ADD_CLAUSES, GSYM ADD1] >>
  PURE_REWRITE_TAC [ADD1] >>
  irule CL_Expr_WScoped_instantiate1 >> simp [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Verify.openRev_shiftFrom  Verify_Denote_OpenRevDenote.lean:123 *)
Theorem CL_Verify_openRev_shiftFrom:
  !e. ~CL_Expr_hasFvar e ==>
    !d n. CL_Expr_shiftFrom 0 (CL_Verify_openRev d n e) =
      CL_Verify_openRev (d + 1) n e
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `n` >>
  simp [CL_Verify_openRev_def, CL_Expr_shiftFrom_eq_self_of_not_hasFvar,
        CL_Expr_shiftFrom_instantiate1, CL_Expr_shiftFrom_def,
        AC ADD_ASSOC ADD_COMM]
QED

(* Lean: ConLeche.Verify.Expr.fvarsBelow_of_fvarLeaves  Verify_Denote_OpenRevDenote.lean:141 *)
Theorem CL_Verify_Expr_fvarsBelow_of_fvarLeaves:
  !e n. (!l. MEM l (CL_Expr_fvarLeaves e) ==> FST l < n) ==>
    CL_Expr_fvarsBelow n e
Proof
  Induct >> simp [CL_Expr_fvarsBelow_def, CL_Expr_fvarLeaves_def, listTheory.MEM_APPEND, DISJ_IMP_THM, FORALL_AND_THM] >>
  metis_tac []
QED
