Theory CL_SetTheory_Derive_Graphs_2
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
  CL_SetTheory_Derive_Graphs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.graph_mem_piSet  SetTheory_Derive_Graphs.lean:159 *)
Theorem CL_SetTheory_graph_mem_piSet:
  !L A B FF. CL_SetTheory L ==>
    (!x. L.Mem x A ==> L.Mem (FF x) (B x)) ==>
    L.Mem (CL_SetTheory_graph L FF A) (CL_SetTheory_piSet L A B)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  rw [CL_SetTheory_mem_piSet, CL_SetTheory_Subset_def,
      CL_SetTheory_mem_graph, CL_SetTheory_mem_sigmaPairs]
  >- (qexists_tac `x` >> simp [] >> qexists_tac `FF x` >> simp []) >>
  qexists_tac `FF x` >> conj_tac
  >- (qexists_tac `x` >> simp []) >>
  metis_tac [CL_SetTheory_kpair_inj]
QED

(* Lean: ConLeche.SetTheory.ne_pt_of_mem_piSet  SetTheory_Derive_Graphs.lean:173 *)
Theorem CL_SetTheory_ne_pt_of_mem_piSet:
  !L A f B. CL_SetTheory L ==>
    L.Mem f (CL_SetTheory_piSet L A B) ==> f <> CL_SetTheory_pt L
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >>
  gvs [CL_SetTheory_mem_piSet, CL_SetTheory_Subset_def] >>
  `L.Mem (CL_SetTheory_ptTag L) (CL_SetTheory_sigmaPairs L A B)` by
    metis_tac [CL_SetTheory_ptTag_mem_pt] >>
  gvs [CL_SetTheory_mem_sigmaPairs] >>
  metis_tac [CL_SetTheory_ptTag_ne_kpair]
QED

(* Lean: ConLeche.SetTheory.app_mem_of_mem_piSet  SetTheory_Derive_Graphs.lean:180 *)
Theorem CL_SetTheory_app_mem_of_mem_piSet:
  !L A f a B. CL_SetTheory L ==>
    L.Mem f (CL_SetTheory_piSet L A B) ==> L.Mem a A ==>
    L.Mem (CL_SetTheory_app L f a) (B a)
Proof
  rpt gen_tac >> strip_tac >> disch_tac >> strip_tac >>
  `f <> CL_SetTheory_pt L` by metis_tac [CL_SetTheory_ne_pt_of_mem_piSet] >>
  gs [CL_SetTheory_mem_piSet, CL_SetTheory_Subset_def] >>
  qpat_x_assum `!x. L.Mem x A ==> ?y. _` (qspec_then `a` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
  `CL_SetTheory_app L f a = y` by metis_tac [CL_SetTheory_app_eq_of_unique] >>
  qpat_x_assum `!z. L.Mem z f ==> _`
    (qspec_then `CL_SetTheory_kpair L a y` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> rw [CL_SetTheory_mem_sigmaPairs] >>
  metis_tac [CL_SetTheory_kpair_inj]
QED

(* Lean: ConLeche.SetTheory.eq_graph_app_of_mem_piSet  SetTheory_Derive_Graphs.lean:189 *)
Theorem CL_SetTheory_eq_graph_app_of_mem_piSet:
  !L A f B. CL_SetTheory L ==>
    L.Mem f (CL_SetTheory_piSet L A B) ==>
    CL_SetTheory_graph L (\x. CL_SetTheory_app L f x) A = f
Proof
  rpt gen_tac >> strip_tac >> disch_tac >>
  `f <> CL_SetTheory_pt L` by metis_tac [CL_SetTheory_ne_pt_of_mem_piSet] >>
  gs [CL_SetTheory_mem_piSet, CL_SetTheory_Subset_def] >>
  qpat_x_assum `CL_SetTheory L` (fn th =>
    match_mp_tac (CONJUNCT1 (REWRITE_RULE [CL_SetTheory_def] th)) >>
    assume_tac th) >>
  simp [CL_SetTheory_mem_graph] >> gen_tac >> eq_tac
  >- (strip_tac >>
      qpat_x_assum `!u. L.Mem u A ==> ?y. _` (qspec_then `x` mp_tac) >>
      impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
      metis_tac [CL_SetTheory_app_eq_of_unique]) >>
  disch_tac >>
  qpat_x_assum `!z. L.Mem z f ==> _` (drule_then mp_tac) >>
  rw [CL_SetTheory_mem_sigmaPairs] >>
  qpat_x_assum `!u. L.Mem u A ==> ?w. _` (qspec_then `x` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
  qexists_tac `x` >> simp [] >>
  metis_tac [CL_SetTheory_app_eq_of_unique]
QED
