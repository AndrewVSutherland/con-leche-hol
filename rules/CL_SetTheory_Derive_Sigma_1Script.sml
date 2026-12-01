Theory CL_SetTheory_Derive_Sigma_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_SetTheory_Core_1 CL_SetTheory_Derive_Empty_1 CL_SetTheory_Derive_Pair_1
  CL_SetTheory_Derive_Sep_1 CL_SetTheory_Derive_Universe_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2
  CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem local_pt_ne_kpair[local]:
  CL_SetTheory L ==> CL_SetTheory_pt L <> CL_SetTheory_kpair L a b
Proof
  simp [CL_SetTheory_def] >> strip_tac >>
  ‘!x. x <> L.upair (L.upair x x) (L.upair x x)’ by (
    gen_tac >> disch_tac >>
    qpat_x_assum ‘!s. (?y. L.Mem y s) ==> _’
      (qspec_then ‘L.upair x (L.upair x x)’ mp_tac) >>
    simp [] >> metis_tac []) >>
  ‘!x y c. L.upair x y = L.upair c c ==> x = c /\ y = c’ by (
    rpt gen_tac >> disch_tac >>
    ‘L.Mem x (L.upair x y) /\ L.Mem y (L.upair x y)’ by simp [] >>
    metis_tac []) >>
  simp [CL_SetTheory_pt_def, CL_SetTheory_ptTag_def,
        CL_SetTheory_kpair_def, CL_SetTheory_sing_def] >> disch_tac >>
  qabbrev_tac ‘e = CL_SetTheory_empty L’ >>
  ‘L.upair e (L.upair (L.upair e e) (L.upair e e)) = L.upair a a’ by
    metis_tac [] >>
  metis_tac []
QED

(* Lean: ConLeche.SetTheory.sfst_pt  SetTheory_Derive_Sigma.lean:105 *)
Theorem CL_SetTheory_sfst_pt:
  CL_SetTheory L ==> CL_SetTheory_sfst L (CL_SetTheory_pt L) = CL_SetTheory_pt L
Proof
  strip_tac >> simp [CL_SetTheory_sfst_def, local_pt_ne_kpair]
QED

(* Lean: ConLeche.SetTheory.ssnd_pt  SetTheory_Derive_Sigma.lean:111 *)
Theorem CL_SetTheory_ssnd_pt:
  CL_SetTheory L ==> CL_SetTheory_ssnd L (CL_SetTheory_pt L) = CL_SetTheory_pt L
Proof
  strip_tac >> simp [CL_SetTheory_ssnd_def, local_pt_ne_kpair]
QED
