Theory CL_SetTheory_Derive_Pair_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_SetTheory_Core_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem CL_SetTheory_ext[local]:
  !L x y. CL_SetTheory L ==> (!z. L.Mem z x <=> L.Mem z y) ==> x = y
Proof
  simp [CL_SetTheory_def]
QED

Theorem CL_SetTheory_mem_upair[local]:
  !L z a b. CL_SetTheory L ==> (L.Mem z (L.upair a b) <=> z = a \/ z = b)
Proof
  simp [CL_SetTheory_def]
QED

Theorem CL_SetTheory_mem_sUnion[local]:
  !L z x. CL_SetTheory L ==>
    (L.Mem z (L.sUnion x) <=> ?y. L.Mem y x /\ L.Mem z y)
Proof
  simp [CL_SetTheory_def]
QED

(* Lean: ConLeche.SetTheory.mem_sing  SetTheory_Derive_Pair.lean:28 *)
Theorem CL_SetTheory_mem_sing:
  !L z a. CL_SetTheory L ==> (L.Mem z (CL_SetTheory_sing L a) <=> z = a)
Proof
  rw [CL_SetTheory_sing_def, CL_SetTheory_mem_upair]
QED

(* Lean: ConLeche.SetTheory.sing_inj  SetTheory_Derive_Pair.lean:31 *)
Theorem CL_SetTheory_sing_inj:
  !L a b. CL_SetTheory L ==> CL_SetTheory_sing L a = CL_SetTheory_sing L b ==> a = b
Proof
  rpt strip_tac >>
  `L.Mem a (CL_SetTheory_sing L a)` by simp [CL_SetTheory_mem_sing] >>
  metis_tac [CL_SetTheory_mem_sing]
QED

(* Lean: ConLeche.SetTheory.sUnion_sing  SetTheory_Derive_Pair.lean:34 *)
Theorem CL_SetTheory_sUnion_sing:
  !L a. CL_SetTheory L ==> L.sUnion (CL_SetTheory_sing L a) = a
Proof
  rpt gen_tac >> disch_tac >>
  drule_then irule CL_SetTheory_ext >> simp [CL_SetTheory_mem_sUnion, CL_SetTheory_mem_sing]
QED

(* Lean: ConLeche.SetTheory.upair_eq_sing  SetTheory_Derive_Pair.lean:58 *)
Theorem CL_SetTheory_upair_eq_sing:
  !L a b c. CL_SetTheory L ==> L.upair a b = CL_SetTheory_sing L c ==> a = c /\ b = c
Proof
  rpt strip_tac >>
  `L.Mem a (L.upair a b) /\ L.Mem b (L.upair a b)` by
    simp [CL_SetTheory_mem_upair] >>
  metis_tac [CL_SetTheory_mem_sing]
QED

(* Lean: ConLeche.SetTheory.mem_upair_left  SetTheory_Derive_Pair.lean:63 *)
Theorem CL_SetTheory_mem_upair_left:
  !L a b. CL_SetTheory L ==> L.Mem a (L.upair a b)
Proof
  rw [CL_SetTheory_mem_upair]
QED

(* Lean: ConLeche.SetTheory.mem_upair_right  SetTheory_Derive_Pair.lean:64 *)
Theorem CL_SetTheory_mem_upair_right:
  !L a b. CL_SetTheory L ==> L.Mem b (L.upair a b)
Proof
  rw [CL_SetTheory_mem_upair]
QED

(* Lean: ConLeche.SetTheory.kpair_inj_left  SetTheory_Derive_Pair.lean:66 *)
Theorem CL_SetTheory_kpair_inj_left:
  !L a b c d. CL_SetTheory L ==> CL_SetTheory_kpair L a b = CL_SetTheory_kpair L c d ==> a = c
Proof
  rw [CL_SetTheory_kpair_def] >>
  `L.Mem (CL_SetTheory_sing L a) (L.upair (CL_SetTheory_sing L c) (L.upair c d))` by
    metis_tac [CL_SetTheory_mem_upair_left] >>
  `CL_SetTheory_sing L a = CL_SetTheory_sing L c \/
   CL_SetTheory_sing L a = L.upair c d` by metis_tac [CL_SetTheory_mem_upair] >>
  metis_tac [CL_SetTheory_sing_inj, CL_SetTheory_upair_eq_sing]
QED

(* Lean: ConLeche.SetTheory.kpair_inj  SetTheory_Derive_Pair.lean:75 *)
Theorem CL_SetTheory_kpair_inj:
  !L a b c d. CL_SetTheory L ==> CL_SetTheory_kpair L a b = CL_SetTheory_kpair L c d ==> a = c /\ b = d
Proof
  rpt strip_tac >>
  `a = c` by metis_tac [CL_SetTheory_kpair_inj_left] >>
  qpat_x_assum `a = c` SUBST_ALL_TAC >> simp [] >>
  fs [CL_SetTheory_kpair_def] >>
  `L.Mem (L.upair c b) (L.upair (CL_SetTheory_sing L c) (L.upair c d)) /\
   L.Mem (L.upair c d) (L.upair (CL_SetTheory_sing L c) (L.upair c b))` by
    metis_tac [CL_SetTheory_mem_upair_right] >>
  `(L.upair c b = CL_SetTheory_sing L c \/ L.upair c b = L.upair c d) /\
   (L.upair c d = CL_SetTheory_sing L c \/ L.upair c d = L.upair c b)` by
    metis_tac [CL_SetTheory_mem_upair] >>
  metis_tac [CL_SetTheory_upair_eq_sing, CL_SetTheory_mem_upair,
             CL_SetTheory_mem_upair_right]
QED

(* Lean: ConLeche.SetTheory.mem_kpair_nonempty  SetTheory_Derive_Pair.lean:101 *)
Theorem CL_SetTheory_mem_kpair_nonempty:
  !L a b z. CL_SetTheory L ==> L.Mem z (CL_SetTheory_kpair L a b) ==> ?w. L.Mem w z
Proof
  rw [CL_SetTheory_kpair_def, CL_SetTheory_mem_upair] >>
  qexists_tac `a` >> simp [CL_SetTheory_mem_sing, CL_SetTheory_mem_upair]
QED
