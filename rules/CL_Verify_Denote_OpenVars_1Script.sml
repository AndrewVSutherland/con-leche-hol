Theory CL_Verify_Denote_OpenVars_1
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
  CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Verify_Subst_1 CL_Verify_Subst_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.openRev_instantiate1_above  Verify_Denote_OpenVars.lean:52 *)
Theorem CL_Verify_openRev_instantiate1_above:
  !a. CL_Expr_looseBVarsBounded 0 a ==>
    !d n e k.
      CL_Verify_openRev d n (CL_Expr_instantiate1 e a (n + k)) =
      CL_Expr_instantiate1 (CL_Verify_openRev d n e) a k
Proof
  rpt strip_tac >> qid_spec_tac `k` >> qid_spec_tac `e` >>
  Induct_on `n` >- simp [CL_Verify_openRev_def] >>
  rpt gen_tac >> PURE_REWRITE_TAC [CL_Verify_openRev_def] >>
  `SUC n + k = n + (k + 1)` by decide_tac >>
  asm_simp_tac bool_ss [] >>
  irule CL_Expr_instantiate1_instantiate1 >>
  simp [CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.Verify.openRev_instantiate1_top  Verify_Denote_OpenVars.lean:69 *)
Theorem CL_Verify_openRev_instantiate1_top:
  !a. CL_Expr_looseBVarsBounded 0 a ==>
    !d n e.
      CL_Verify_openRev d n (CL_Expr_instantiate1 e a n) =
      CL_Expr_instantiate1 (CL_Verify_openRev d n e) a 0
Proof
  rpt strip_tac >>
  drule CL_Verify_openRev_instantiate1_above >>
  disch_then (qspecl_then [`d`, `n`, `e`, `0`] mp_tac) >> simp []
QED
