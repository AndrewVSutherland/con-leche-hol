Theory CL_SetTheory_Derive_Pt_1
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
  CL_SetTheory_Derive_Sep_1 CL_SetTheory_Derive_Universe_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.mem_ptTag  SetTheory_Derive_Pt.lean:48 *)
Theorem CL_SetTheory_mem_ptTag:
  CL_SetTheory L ==>
  (L.Mem z (CL_SetTheory_ptTag L) <=> z = (CL_SetTheory_empty L) \/ z = (CL_SetTheory_sing L (CL_SetTheory_sing L (CL_SetTheory_empty L))))
Proof
  simp [CL_SetTheory_ptTag_def] >>
  strip_tac >>
  drule (DISCH_ALL (List.nth (CONJUNCTS (UNDISCH (#1 (EQ_IMP_RULE (SPEC_ALL CL_SetTheory_def)))), 1))) >>
  simp []
QED

(* Lean: ConLeche.SetTheory.empty_mem_ptTag  SetTheory_Derive_Pt.lean:51 *)
Theorem CL_SetTheory_empty_mem_ptTag:
  CL_SetTheory L ==>
  L.Mem (CL_SetTheory_empty L) (CL_SetTheory_ptTag L)
Proof
  simp [CL_SetTheory_mem_ptTag]
QED

(* Lean: ConLeche.SetTheory.ptTag_ne_sing  SetTheory_Derive_Pt.lean:54 *)
Theorem CL_SetTheory_ptTag_ne_sing:
  CL_SetTheory L ==>
  (CL_SetTheory_ptTag L) <> CL_SetTheory_sing L a
Proof
  simp [CL_SetTheory_ptTag_def] >> rpt strip_tac >>
  ‘CL_SetTheory_empty L = a /\
   CL_SetTheory_sing L (CL_SetTheory_sing L (CL_SetTheory_empty L)) = a’
    by metis_tac [CL_SetTheory_upair_eq_sing] >>
  ‘L.Mem (CL_SetTheory_sing L (CL_SetTheory_empty L))
     (CL_SetTheory_sing L (CL_SetTheory_sing L (CL_SetTheory_empty L)))’
    by simp [CL_SetTheory_mem_sing] >>
  metis_tac [CL_SetTheory_ne_empty_of_mem]
QED

(* Lean: ConLeche.SetTheory.ptTag_ne_kpair  SetTheory_Derive_Pt.lean:61 *)
Theorem CL_SetTheory_ptTag_ne_kpair:
  CL_SetTheory L ==>
  (CL_SetTheory_ptTag L) <> CL_SetTheory_kpair L a b
Proof
  rpt strip_tac >>
  ‘L.Mem (CL_SetTheory_empty L) (CL_SetTheory_kpair L a b)’
    by metis_tac [GEN_ALL CL_SetTheory_empty_mem_ptTag] >>
  metis_tac [CL_SetTheory_mem_kpair_nonempty, CL_SetTheory_not_mem_empty]
QED

(* Lean: ConLeche.SetTheory.mem_pt  SetTheory_Derive_Pt.lean:71 *)
Theorem CL_SetTheory_mem_pt:
  CL_SetTheory L ==>
  (L.Mem z (CL_SetTheory_pt L) <=> z = (CL_SetTheory_ptTag L))
Proof
  simp [CL_SetTheory_pt_def, CL_SetTheory_mem_sing]
QED

(* Lean: ConLeche.SetTheory.ptTag_mem_pt  SetTheory_Derive_Pt.lean:73 *)
Theorem CL_SetTheory_ptTag_mem_pt:
  CL_SetTheory L ==>
  L.Mem (CL_SetTheory_ptTag L) (CL_SetTheory_pt L)
Proof
  simp [CL_SetTheory_mem_pt]
QED

(* Lean: ConLeche.SetTheory.pt_ne_empty  SetTheory_Derive_Pt.lean:75 *)
Theorem CL_SetTheory_pt_ne_empty:
  CL_SetTheory L ==>
  (CL_SetTheory_pt L) <> (CL_SetTheory_empty L)
Proof
  metis_tac [GEN_ALL CL_SetTheory_ptTag_mem_pt, CL_SetTheory_ne_empty_of_mem]
QED

(* Lean: ConLeche.SetTheory.pt_ne_kpair  SetTheory_Derive_Pt.lean:78 *)
Theorem CL_SetTheory_pt_ne_kpair:
  CL_SetTheory L ==>
  (CL_SetTheory_pt L) <> CL_SetTheory_kpair L a b
Proof
  rpt strip_tac >>
  ‘L.upair (CL_SetTheory_sing L a) (L.upair a b) =
   CL_SetTheory_sing L (CL_SetTheory_ptTag L)’
    by metis_tac [CL_SetTheory_pt_def, CL_SetTheory_kpair_def] >>
  metis_tac [CL_SetTheory_upair_eq_sing, GEN_ALL CL_SetTheory_ptTag_ne_sing]
QED

(* Lean: ConLeche.SetTheory.eq_of_mem_pt  SetTheory_Derive_Pt.lean:94 *)
Theorem CL_SetTheory_eq_of_mem_pt:
  CL_SetTheory L ==>
  L.Mem x (CL_SetTheory_pt L) ==> L.Mem y (CL_SetTheory_pt L) ==> x = y
Proof
  simp [CL_SetTheory_mem_pt]
QED

(* Lean: ConLeche.SetTheory.mem_unitSet_iff  SetTheory_Derive_Pt.lean:101 *)
Theorem CL_SetTheory_mem_unitSet_iff:
  CL_SetTheory L ==>
  (L.Mem z (CL_SetTheory_unitSet L) <=> z = (CL_SetTheory_pt L))
Proof
  simp [CL_SetTheory_unitSet_def, CL_SetTheory_mem_sing]
QED

(* Lean: ConLeche.SetTheory.pt_mem_unitSet  SetTheory_Derive_Pt.lean:103 *)
Theorem CL_SetTheory_pt_mem_unitSet:
  CL_SetTheory L ==>
  L.Mem (CL_SetTheory_pt L) (CL_SetTheory_unitSet L)
Proof
  simp [CL_SetTheory_mem_unitSet_iff]
QED

(* Lean: ConLeche.SetTheory.unitSet_ne_empty  SetTheory_Derive_Pt.lean:105 *)
Theorem CL_SetTheory_unitSet_ne_empty:
  CL_SetTheory L ==>
  (CL_SetTheory_unitSet L) <> (CL_SetTheory_empty L)
Proof
  metis_tac [GEN_ALL CL_SetTheory_pt_mem_unitSet, CL_SetTheory_ne_empty_of_mem]
QED

(* Lean: ConLeche.SetTheory.mem_univZero  SetTheory_Derive_Pt.lean:112 *)
Theorem CL_SetTheory_mem_univZero:
  CL_SetTheory L ==>
  (L.Mem TT (CL_SetTheory_univZero L) <=> CL_SetTheory_Subset L TT (CL_SetTheory_unitSet L))
Proof
  simp [CL_SetTheory_univZero_def, CL_SetTheory_mem_power_iff_subset]
QED

(* Lean: ConLeche.SetTheory.pt_not_mem_univZero  SetTheory_Derive_Pt.lean:115 *)
Theorem CL_SetTheory_pt_not_mem_univZero:
  CL_SetTheory L ==>
  ~(L.Mem (CL_SetTheory_pt L) (CL_SetTheory_univZero L))
Proof
  rpt strip_tac >>
  ‘L.Mem (CL_SetTheory_ptTag L) (CL_SetTheory_unitSet L)’
    by metis_tac [GEN_ALL CL_SetTheory_mem_univZero, CL_SetTheory_Subset_def,
                 GEN_ALL CL_SetTheory_ptTag_mem_pt] >>
  metis_tac [GEN_ALL CL_SetTheory_mem_unitSet_iff, GEN_ALL CL_SetTheory_mem_pt,
             CL_SetTheory_not_mem_self]
QED
