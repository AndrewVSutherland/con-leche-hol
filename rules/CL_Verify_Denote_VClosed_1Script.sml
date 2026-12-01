Theory CL_Verify_Denote_VClosed_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_Term_Syntax_1 CL_Term_Subst_1 CL_Term_Subst_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Term.Term.bvarsBelow.mono  Verify_Denote_VClosed.lean:43 *)
Theorem CL_Term_Term_bvarsBelow_mono:
  !v m n. m <= n ==> CL_Term_Term_bvarsBelow m v ==> CL_Term_Term_bvarsBelow n v
Proof
  Induct >> rw[CL_Term_Term_bvarsBelow_def] >>
  metis_tac[LESS_LESS_EQ_TRANS, LE_ADD_RCANCEL]
QED

(* Lean: ConLeche.Term.Term.liftN_eq_self  Verify_Denote_VClosed.lean:63 *)
Theorem CL_Term_Term_liftN_eq_self:
  !v k. CL_Term_Term_bvarsBelow k v ==> !n. CL_Term_Term_liftN n v k = v
Proof
  Induct >> rw[CL_Term_Term_bvarsBelow_def, CL_Term_Term_liftN_def] >>
  simp[]
QED

(* Lean: ConLeche.Term.Term.inst_eq_self  Verify_Denote_VClosed.lean:85 *)
Theorem CL_Term_Term_inst_eq_self:
  !v k. CL_Term_Term_bvarsBelow k v ==> !a. CL_Term_Term_inst v a k = v
Proof
  Induct >> rw[CL_Term_Term_bvarsBelow_def, CL_Term_Term_inst_def] >>
  simp[]
QED

(* Lean: ConLeche.Term.Term.inst_eq_self_of_closed  Verify_Denote_VClosed.lean:107 *)
Theorem CL_Term_Term_inst_eq_self_of_closed:
  !v. CL_Term_Term_Closed v ==> !a k. CL_Term_Term_inst v a k = v
Proof
  rw[CL_Term_Term_Closed_def] >>
  irule CL_Term_Term_inst_eq_self >>
  metis_tac[CL_Term_Term_bvarsBelow_mono, ZERO_LESS_EQ]
QED
