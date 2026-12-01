Theory CL_SetTheory_Derive_TypeU_1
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
  CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.Fib  SetTheory_Derive_TypeU.lean:63 *)
Definition CL_SetTheory_Fib_def:
  CL_SetTheory_Fib L p X <=>
    if p then L.Mem X (CL_SetTheory_univZero L) else CL_SetTheory_Strict L X
End

(* Lean: ConLeche.SetTheory.Fib_true  SetTheory_Derive_TypeU.lean:68 *)
Theorem CL_SetTheory_Fib_true:
  !L X.
    CL_SetTheory L ==>
    (CL_SetTheory_Fib L T X <=> L.Mem X (CL_SetTheory_univZero L))
Proof
  simp [CL_SetTheory_Fib_def]
QED

(* Lean: ConLeche.SetTheory.Fib_false  SetTheory_Derive_TypeU.lean:69 *)
Theorem CL_SetTheory_Fib_false:
  !L X.
    CL_SetTheory L ==>
    (CL_SetTheory_Fib L F X <=> CL_SetTheory_Strict L X)
Proof
  simp [CL_SetTheory_Fib_def]
QED

(* Lean: ConLeche.SetTheory.ne_pt_of_mem_univZero  SetTheory_Derive_TypeU.lean:95 *)
Theorem CL_SetTheory_ne_pt_of_mem_univZero:
  !L TT.
    CL_SetTheory L ==>
    L.Mem TT (CL_SetTheory_univZero L) ==> TT <> CL_SetTheory_pt L
Proof
  metis_tac [CL_SetTheory_pt_not_mem_univZero]
QED

(* Lean: ConLeche.SetTheory.IsTy.ne_pt  SetTheory_Derive_TypeU.lean:98 *)
Theorem CL_SetTheory_IsTy_ne_pt:
  !L TT.
    CL_SetTheory L ==>
    CL_SetTheory_IsTy L TT ==> TT <> CL_SetTheory_pt L
Proof
  rw [CL_SetTheory_IsTy_def, CL_SetTheory_Strict_def] >>
  metis_tac [CL_SetTheory_ne_pt_of_mem_univZero]
QED

(* Lean: ConLeche.SetTheory.IsTy_of_Fib  SetTheory_Derive_TypeU.lean:103 *)
Theorem CL_SetTheory_IsTy_of_Fib:
  !L p X.
    CL_SetTheory L ==>
    CL_SetTheory_Fib L p X ==> CL_SetTheory_IsTy L X
Proof
  rpt gen_tac >> Cases_on `p` >>
  simp [CL_SetTheory_Fib_def, CL_SetTheory_IsTy_def]
QED

(* Lean: ConLeche.SetTheory.ne_pt_of_mem_strict  SetTheory_Derive_TypeU.lean:113 *)
Theorem CL_SetTheory_ne_pt_of_mem_strict:
  !L TT x.
    CL_SetTheory L ==>
    CL_SetTheory_Strict L TT ==> L.Mem x TT ==> x <> CL_SetTheory_pt L
Proof
  rw [CL_SetTheory_Strict_def] >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.IsTy.eq_of_ne_pt  SetTheory_Derive_TypeU.lean:117 *)
Theorem CL_SetTheory_IsTy_eq_of_ne_pt:
  !L TT x y.
    CL_SetTheory L ==>
    CL_SetTheory_IsTy L TT ==> L.Mem x TT ==> L.Mem y TT ==>
     (x <> CL_SetTheory_pt L ==> y <> CL_SetTheory_pt L ==> x = y) ==> x = y
Proof
  rw [CL_SetTheory_IsTy_def] >>
  metis_tac [CL_SetTheory_eq_pt_of_mem_univZero, CL_SetTheory_ne_pt_of_mem_strict]
QED

(* Lean: ConLeche.SetTheory.ne_pt_of_two  SetTheory_Derive_TypeU.lean:126 *)
Theorem CL_SetTheory_ne_pt_of_two:
  !L X a b.
    CL_SetTheory L ==>
    L.Mem a X ==> L.Mem b X ==> a <> b ==> X <> CL_SetTheory_pt L
Proof
  metis_tac [CL_SetTheory_eq_of_mem_pt]
QED

(* Lean: ConLeche.SetTheory.strict_empty  SetTheory_Derive_TypeU.lean:141 *)
Theorem CL_SetTheory_strict_empty:
  !L.
    CL_SetTheory L ==>
    CL_SetTheory_Strict L (CL_SetTheory_empty L)
Proof
  rw [CL_SetTheory_Strict_def] >>
  metis_tac [CL_SetTheory_pt_ne_empty, CL_SetTheory_not_mem_empty]
QED

(* Lean: ConLeche.SetTheory.univZero_ne_pt  SetTheory_Derive_TypeU.lean:144 *)
Theorem CL_SetTheory_univZero_ne_pt:
  !L.
    CL_SetTheory L ==>
    CL_SetTheory_univZero L <> CL_SetTheory_pt L
Proof
  gen_tac >> disch_tac >>
  `L.Mem (CL_SetTheory_unitSet L) (CL_SetTheory_univZero L)` by
    simp [CL_SetTheory_mem_univZero, CL_SetTheory_Subset_refl] >>
  `L.Mem (CL_SetTheory_empty L) (CL_SetTheory_univZero L)` by
    simp [CL_SetTheory_mem_univZero, CL_SetTheory_empty_subset] >>
  metis_tac [CL_SetTheory_ne_pt_of_two, CL_SetTheory_unitSet_ne_empty]
QED

(* Lean: ConLeche.SetTheory.strict_univZero  SetTheory_Derive_TypeU.lean:148 *)
Theorem CL_SetTheory_strict_univZero:
  !L.
    CL_SetTheory L ==>
    CL_SetTheory_Strict L (CL_SetTheory_univZero L)
Proof
  simp [CL_SetTheory_Strict_def, CL_SetTheory_univZero_ne_pt,
        CL_SetTheory_pt_not_mem_univZero]
QED

(* Lean: ConLeche.SetTheory.strict_piSet  SetTheory_Derive_TypeU.lean:155 *)
Theorem CL_SetTheory_strict_piSet:
  !L A B.
    CL_SetTheory L ==>
    CL_SetTheory_Strict L (CL_SetTheory_piSet L A B)
Proof
  rw [CL_SetTheory_Strict_def] >-
   (CCONTR_TAC >> gvs [] >>
    `L.Mem (CL_SetTheory_ptTag L) (CL_SetTheory_piSet L A B)` by
      metis_tac [CL_SetTheory_ptTag_mem_pt] >>
    drule_all CL_SetTheory_eq_graph_app_of_mem_piSet >> strip_tac >>
    `L.Mem (CL_SetTheory_graph L (\x. CL_SetTheory_app L (CL_SetTheory_ptTag L) x) A)
           (CL_SetTheory_pt L)` by metis_tac [CL_SetTheory_ptTag_mem_pt] >>
    metis_tac [CL_SetTheory_graph_not_mem_pt]) >>
  metis_tac [CL_SetTheory_ne_pt_of_mem_piSet]
QED

(* Lean: ConLeche.SetTheory.IsTy_of_strict  SetTheory_Derive_TypeU.lean:171 *)
Theorem CL_SetTheory_IsTy_of_strict:
  !L X.
    CL_SetTheory L ==>
    CL_SetTheory_Strict L X ==> CL_SetTheory_IsTy L X
Proof
  simp [CL_SetTheory_IsTy_def]
QED

(* Lean: ConLeche.SetTheory.univZero_mem_tg_succ  SetTheory_Derive_TypeU.lean:175 *)
Theorem CL_SetTheory_univZero_mem_tg_succ:
  !L n.
    CL_SetTheory L ==>
    L.Mem (CL_SetTheory_univZero L) (CL_SetTheory_tg L (n + 1))
Proof
  rpt strip_tac >>
  `L.Mem (CL_SetTheory_univZero L) (CL_SetTheory_tg L 1)` by
    (qspecl_then [`L`, `0`] mp_tac CL_SetTheory_tg_mem_tg >>
     simp [CL_SetTheory_tg_zero]) >>
  `CL_SetTheory_Subset L (CL_SetTheory_tg L 1) (CL_SetTheory_tg L (n + 1))` by
    (irule CL_SetTheory_tg_mono >> simp []) >>
  fs [CL_SetTheory_Subset_def]
QED
