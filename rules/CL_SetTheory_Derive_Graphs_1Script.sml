Theory CL_SetTheory_Derive_Graphs_1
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
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.mem_graph  SetTheory_Derive_Graphs.lean:36 *)
Theorem CL_SetTheory_mem_graph:
  !L FF A p. CL_SetTheory L ==>
    (L.Mem p (CL_SetTheory_graph L FF A) <=>
      ?x. L.Mem x A /\ p = CL_SetTheory_kpair L x (FF x))
Proof
simp [CL_SetTheory_graph_def, CL_SetTheory_def]
QED

(* Lean: ConLeche.SetTheory.graph_ne_pt  SetTheory_Derive_Graphs.lean:39 *)
Theorem CL_SetTheory_graph_ne_pt:
  !L FF A. CL_SetTheory L ==>
    CL_SetTheory_graph L FF A <> CL_SetTheory_pt L
Proof
  rpt gen_tac >> strip_tac >>
  `~L.Mem (CL_SetTheory_ptTag L) (CL_SetTheory_graph L FF A)` by
    (simp [CL_SetTheory_mem_graph] >> metis_tac [CL_SetTheory_ptTag_ne_kpair]) >>
  metis_tac [CL_SetTheory_ptTag_mem_pt]
QED

(* Lean: ConLeche.SetTheory.graph_not_mem_pt  SetTheory_Derive_Graphs.lean:45 *)
Theorem CL_SetTheory_graph_not_mem_pt:
  !L FF A. CL_SetTheory L ==>
    ~L.Mem (CL_SetTheory_graph L FF A) (CL_SetTheory_pt L)
Proof
rpt gen_tac >> strip_tac >> strip_tac >>
  `L.Mem (CL_SetTheory_empty L) (CL_SetTheory_graph L FF A)` by
    metis_tac [CL_SetTheory_mem_pt, CL_SetTheory_empty_mem_ptTag] >>
  `?x. L.Mem x A /\ CL_SetTheory_empty L = CL_SetTheory_kpair L x (FF x)` by
    metis_tac [CL_SetTheory_mem_graph] >>
  pop_assum strip_assume_tac >>
  `L.Mem (CL_SetTheory_sing L x) (CL_SetTheory_kpair L x (FF x))` by
    simp [CL_SetTheory_kpair_def, CL_SetTheory_mem_upair_left] >>
  metis_tac [CL_SetTheory_not_mem_empty]
QED

(* Lean: ConLeche.SetTheory.graph_congr  SetTheory_Derive_Graphs.lean:55 *)
Theorem CL_SetTheory_graph_congr:
  !L FF FF' A. CL_SetTheory L ==>
    (!x. L.Mem x A ==> FF x = FF' x) ==>
    CL_SetTheory_graph L FF A = CL_SetTheory_graph L FF' A
Proof
rw [CL_SetTheory_graph_def] >> irule CL_SetTheory_image_congr >> simp []
QED

(* Lean: ConLeche.SetTheory.graph_dom_unique  SetTheory_Derive_Graphs.lean:59 *)
Theorem CL_SetTheory_graph_dom_unique:
  !L FF FF' A A'. CL_SetTheory L ==>
    CL_SetTheory_graph L FF A = CL_SetTheory_graph L FF' A' ==> A = A'
Proof
rpt gen_tac >> strip_tac >> disch_tac >>
  `!G H D E. CL_SetTheory_graph L G D = CL_SetTheory_graph L H E ==>
             !x. L.Mem x D ==> L.Mem x E` by
    (rpt strip_tac >>
     `L.Mem (CL_SetTheory_kpair L x (G x)) (CL_SetTheory_graph L G D)` by
       (simp [CL_SetTheory_mem_graph] >> metis_tac []) >>
     `L.Mem (CL_SetTheory_kpair L x (G x)) (CL_SetTheory_graph L H E)` by
       metis_tac [] >>
     `?y. L.Mem y E /\ CL_SetTheory_kpair L x (G x) = CL_SetTheory_kpair L y (H y)` by
       metis_tac [CL_SetTheory_mem_graph] >>
     pop_assum strip_assume_tac >> metis_tac [CL_SetTheory_kpair_inj]) >>
  pop_assum (fn th =>
    `!x. L.Mem x A <=> L.Mem x A'` by
      metis_tac [Q.SPECL [`FF`, `FF'`, `A`, `A'`] th,
                 Q.SPECL [`FF'`, `FF`, `A'`, `A`] th]) >>
  fs [CL_SetTheory_def] >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.app_pt  SetTheory_Derive_Graphs.lean:79 *)
Theorem CL_SetTheory_app_pt:
  !L a. CL_SetTheory L ==>
    CL_SetTheory_app L (CL_SetTheory_pt L) a = CL_SetTheory_pt L
Proof
simp [CL_SetTheory_app_def]
QED

(* Lean: ConLeche.SetTheory.app_eq_of_unique  SetTheory_Derive_Graphs.lean:82 *)
Theorem CL_SetTheory_app_eq_of_unique:
  !L f a b. CL_SetTheory L ==>
    f <> CL_SetTheory_pt L ==>
    L.Mem (CL_SetTheory_kpair L a b) f ==>
    (!y. L.Mem (CL_SetTheory_kpair L a y) f ==> y = b) ==>
    CL_SetTheory_app L f a = b
Proof
rpt gen_tac >> strip_tac >> rpt disch_tac >>
  simp [CL_SetTheory_app_def] >>
  `L.Mem b (L.sUnion (L.sUnion f))` by
    (`L.Mem (L.upair a b) (CL_SetTheory_kpair L a b)` by
        simp [CL_SetTheory_kpair_def, CL_SetTheory_mem_upair_right] >>
     fs [CL_SetTheory_def] >> metis_tac [CL_SetTheory_mem_upair_right]) >>
  `CL_SetTheory_sep L (L.sUnion (L.sUnion f))
     (\y. L.Mem (CL_SetTheory_kpair L a y) f) = CL_SetTheory_sing L b` by
    (`!u v. (!z. L.Mem z u <=> L.Mem z v) ==> u = v` by
        fs [CL_SetTheory_def] >>
     first_x_assum irule >>
     simp [CL_SetTheory_mem_sep, CL_SetTheory_mem_sing] >> metis_tac []) >>
  simp [CL_SetTheory_sUnion_sing]
QED

(* Lean: ConLeche.SetTheory.app_graph  SetTheory_Derive_Graphs.lean:98 *)
Theorem CL_SetTheory_app_graph:
  !L FF A a. CL_SetTheory L ==>
    L.Mem a A ==> CL_SetTheory_app L (CL_SetTheory_graph L FF A) a = FF a
Proof
rpt strip_tac >> irule CL_SetTheory_app_eq_of_unique >>
  simp [CL_SetTheory_graph_ne_pt, CL_SetTheory_mem_graph] >>
  metis_tac [CL_SetTheory_kpair_inj]
QED

(* Lean: ConLeche.SetTheory.mem_sigmaPairs  SetTheory_Derive_Graphs.lean:111 *)
Theorem CL_SetTheory_mem_sigmaPairs:
  !L A p B. CL_SetTheory L ==>
    (L.Mem p (CL_SetTheory_sigmaPairs L A B) <=>
      ?x. L.Mem x A /\ ?y. L.Mem y (B x) /\ p = CL_SetTheory_kpair L x y)
Proof
rpt gen_tac >> strip_tac >>
  `!z a. L.Mem z (L.sUnion a) <=> ?s. L.Mem s a /\ L.Mem z s` by
    fs [CL_SetTheory_def] >>
  `!F a z. L.Mem z (L.image F a) <=> ?x. L.Mem x a /\ z = F x` by
    fs [CL_SetTheory_def] >>
  simp [CL_SetTheory_sigmaPairs_def] >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.sigmaPairs_congr  SetTheory_Derive_Graphs.lean:124 *)
Theorem CL_SetTheory_sigmaPairs_congr:
  !L A B B'. CL_SetTheory L ==>
    (!x. L.Mem x A ==> B x = B' x) ==>
    CL_SetTheory_sigmaPairs L A B = CL_SetTheory_sigmaPairs L A B'
Proof
rpt gen_tac >> strip_tac >> disch_tac >>
  PURE_REWRITE_TAC [CL_SetTheory_sigmaPairs_def] >> AP_TERM_TAC >>
  irule CL_SetTheory_image_congr >> simp []
QED

(* Lean: ConLeche.IsTGUniverse.sigmaPairs_mem  SetTheory_Derive_Graphs.lean:130 *)
Theorem CL_IsTGUniverse_sigmaPairs_mem:
  !L U A B. CL_SetTheory L ==>
    CL_IsTGUniverse L.Mem U ==> L.Mem A U ==>
    (!x. L.Mem x A ==> L.Mem (B x) U) ==>
    L.Mem (CL_SetTheory_sigmaPairs L A B) U
Proof
rpt gen_tac >> strip_tac >> rpt disch_tac >>
  PURE_REWRITE_TAC [CL_SetTheory_sigmaPairs_def] >>
  irule CL_IsTGUniverse_famUnion_mem >> simp [] >> rpt strip_tac >>
  irule CL_IsTGUniverse_image_mem >> simp [] >> rpt strip_tac >>
  irule CL_IsTGUniverse_kpair_mem >>
  metis_tac [CL_IsTGUniverse_transitive]
QED

(* Lean: ConLeche.SetTheory.mem_piSet  SetTheory_Derive_Graphs.lean:143 *)
Theorem CL_SetTheory_mem_piSet:
  !L A f B. CL_SetTheory L ==>
    (L.Mem f (CL_SetTheory_piSet L A B) <=>
      CL_SetTheory_Subset L f (CL_SetTheory_sigmaPairs L A B) /\
      !x. L.Mem x A ==>
        ?y. L.Mem (CL_SetTheory_kpair L x y) f /\
          !y'. L.Mem (CL_SetTheory_kpair L x y') f ==> y' = y)
Proof
rpt gen_tac >> strip_tac >>
  simp [CL_SetTheory_piSet_def, CL_SetTheory_mem_sep,
        CL_SetTheory_mem_power_iff_subset]
QED

(* Lean: ConLeche.SetTheory.piSet_congr  SetTheory_Derive_Graphs.lean:149 *)
Theorem CL_SetTheory_piSet_congr:
  !L A B B'. CL_SetTheory L ==>
    (!x. L.Mem x A ==> B x = B' x) ==>
    CL_SetTheory_piSet L A B = CL_SetTheory_piSet L A B'
Proof
rpt gen_tac >> strip_tac >> disch_tac >>
  `CL_SetTheory_sigmaPairs L A B = CL_SetTheory_sigmaPairs L A B'` by
    (irule CL_SetTheory_sigmaPairs_congr >> simp []) >>
  simp [CL_SetTheory_piSet_def]
QED

(* Lean: ConLeche.IsTGUniverse.piSet_mem  SetTheory_Derive_Graphs.lean:154 *)
Theorem CL_IsTGUniverse_piSet_mem:
  !L U A B. CL_SetTheory L ==>
    CL_IsTGUniverse L.Mem U ==> L.Mem A U ==>
    (!x. L.Mem x A ==> L.Mem (B x) U) ==>
    L.Mem (CL_SetTheory_piSet L A B) U
Proof
rpt gen_tac >> strip_tac >> rpt disch_tac >>
  `L.Mem (CL_SetTheory_sigmaPairs L A B) U` by
    (irule CL_IsTGUniverse_sigmaPairs_mem >> simp []) >>
  `L.Mem (L.power (CL_SetTheory_sigmaPairs L A B)) U` by
    (irule CL_IsTGUniverse_power_mem >> simp []) >>
  PURE_REWRITE_TAC [CL_SetTheory_piSet_def] >>
  metis_tac [CL_IsTGUniverse_mem_of_subset_mem, CL_SetTheory_sep_subset]
QED
