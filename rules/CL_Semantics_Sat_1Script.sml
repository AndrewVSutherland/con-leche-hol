Theory CL_Semantics_Sat_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_SetTheory_Core_1 CL_Term_Syntax_1 CL_SetTheory_Derive_Empty_1
  CL_SetTheory_Derive_Pair_1 CL_SetTheory_Derive_Sep_1 CL_SetTheory_Derive_Universe_1 CL_SetTheory_Derive_Pt_1
  CL_SetTheory_Derive_Pt_2 CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1
  CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
  CL_Semantics_Interp_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.Sat_nil  Semantics_Sat.lean:32 *)
Theorem CL_Semantics_Sat_nil:
  !L rho. CL_SetTheory L ==> CL_Semantics_Sat L [] rho
Proof
  simp [CL_Semantics_Sat_def, oEL_def]
QED

(* Lean: ConLeche.Semantics.Sat_cons  Semantics_Sat.lean:36 *)
Theorem CL_Semantics_Sat_cons:
  !L Deltaa Aa rho x.
    CL_SetTheory L ==>
    CL_Semantics_Sat L Deltaa rho ==>
    L.Mem x (CL_Semantics_interp L rho Aa) ==>
    CL_Semantics_Sat L (Aa::Deltaa) (CL_Semantics_cons x rho)
Proof
  PURE_REWRITE_TAC [CL_Semantics_Sat_def] >> rpt strip_tac >>
  rename1 `oEL idx _ = SOME term` >> Cases_on `idx` >>
  gvs [oEL_def, GSYM ADD1, ADD_CLAUSES, CL_Semantics_cons_def, ETA_AX] >>
  rename1 `oEL idx Deltaa = SOME term` >>
  first_x_assum (qspecl_then [`idx`, `term`] mp_tac) >>
  simp [AC ADD_ASSOC ADD_COMM]
QED

(* Lean: ConLeche.Semantics.Sat_tail  Semantics_Sat.lean:53 *)
Theorem CL_Semantics_Sat_tail:
  !L Deltaa Ba rho.
    CL_SetTheory L ==>
    CL_Semantics_Sat L (Ba::Deltaa) rho ==>
    CL_Semantics_Sat L Deltaa (\j. rho (j + 1))
Proof
  PURE_REWRITE_TAC [CL_Semantics_Sat_def] >> rpt strip_tac >>
  rename1 `oEL idx _ = SOME term` >>
  first_x_assum (qspecl_then [`SUC idx`, `term`] mp_tac) >>
  simp [oEL_def, GSYM ADD1, ADD_CLAUSES]
QED

(* Lean: ConLeche.Semantics.Sat_drop  Semantics_Sat.lean:60 *)
Theorem CL_Semantics_Sat_drop:
  !L Delta rho.
    CL_SetTheory L ==>
    CL_Semantics_Sat L Delta rho ==>
    !m. CL_Semantics_Sat L (DROP m Delta) (\j. rho (j + m))
Proof
  PURE_REWRITE_TAC [CL_Semantics_Sat_def, oEL_DROP] >> rpt strip_tac >>
  rename1 `oEL (m + idx) _ = SOME term` >>
  first_x_assum (qspecl_then [`m + idx`, `term`] mp_tac) >>
  simp [AC ADD_ASSOC ADD_COMM]
QED
