Theory CL_SetTheory_Derive_Universe_1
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
  CL_SetTheory_Derive_Sep_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.IsTGUniverse.transitive  SetTheory_Derive_Universe.lean:34 *)
Theorem CL_IsTGUniverse_transitive:
  !L U. CL_SetTheory L ==> CL_IsTGUniverse L.Mem U ==>
    !y z. L.Mem y U ==> L.Mem z y ==> L.Mem z U
Proof
simp [CL_IsTGUniverse_def] >> metis_tac []
QED

(* Lean: ConLeche.IsTGUniverse.mem_of_subset_mem  SetTheory_Derive_Universe.lean:37 *)
Theorem CL_IsTGUniverse_mem_of_subset_mem:
  !L U. CL_SetTheory L ==> CL_IsTGUniverse L.Mem U ==>
    !y z. L.Mem y U ==> CL_SetTheory_Subset L z y ==> L.Mem z U
Proof
  simp [CL_IsTGUniverse_def, CL_SetTheory_Subset_def] >> metis_tac []
QED

(* Lean: ConLeche.IsTGUniverse.subset_of_mem  SetTheory_Derive_Universe.lean:40 *)
Theorem CL_IsTGUniverse_subset_of_mem:
  !L U. CL_SetTheory L ==> CL_IsTGUniverse L.Mem U ==>
    !y. L.Mem y U ==> CL_SetTheory_Subset L y U
Proof
simp [CL_SetTheory_Subset_def] >> metis_tac [CL_IsTGUniverse_transitive]
QED

(* Lean: ConLeche.IsTGUniverse.power_mem  SetTheory_Derive_Universe.lean:43 *)
Theorem CL_IsTGUniverse_power_mem:
  !L U. CL_SetTheory L ==> CL_IsTGUniverse L.Mem U ==>
    !y. L.Mem y U ==> L.Mem (L.power y) U
Proof
  rpt strip_tac >>
  `?p. L.Mem p U /\ (!z. CL_SetTheory_Subset L z y ==> L.Mem z p)` by
    fs [CL_IsTGUniverse_def, CL_SetTheory_Subset_def] >>
  `CL_SetTheory_Subset L (L.power y) p` by
    (rw [CL_SetTheory_Subset_def] >>
     metis_tac [CL_SetTheory_mem_power_iff_subset]) >>
  metis_tac [CL_IsTGUniverse_mem_of_subset_mem]
QED

Theorem CLTG_member_or_surj[local]:
  !L U A. CL_IsTGUniverse L.Mem U ==> CL_SetTheory_Subset L A U ==>
    L.Mem A U \/
    ?f. (!x. L.Mem x A ==> L.Mem (f x) U) /\
        (!z. L.Mem z U ==> ?x. L.Mem x A /\ f x = z)
Proof
  simp [CL_IsTGUniverse_def, CL_SetTheory_Subset_def] >>
  rpt strip_tac >>
  qpat_x_assum `!y. _ ==> CL_Equinumerous _ _ _ \/ _`
    (qspec_then `A` mp_tac) >>
  simp [CL_Equinumerous_def] >> metis_tac []
QED

(* Lean: ConLeche.IsTGUniverse.covered_mem  SetTheory_Derive_Universe.lean:47 *)
Theorem CL_IsTGUniverse_covered_mem:
  !L U. CL_SetTheory L ==> CL_IsTGUniverse L.Mem U ==>
    !II SS FF. L.Mem II U ==> CL_SetTheory_Subset L SS U ==>
      (!b. L.Mem b SS ==> ?x. L.Mem x II /\ FF x = b) ==> L.Mem SS U
Proof
rpt strip_tac >>
  drule_all CLTG_member_or_surj >> strip_tac >> simp [] >>
  qabbrev_tac `DD = CL_SetTheory_sep L II (\x. ~L.Mem x (f (FF x)))` >>
  `CL_SetTheory_Subset L DD II` by simp [Abbr`DD`, CL_SetTheory_sep_subset] >>
  `L.Mem DD U` by
    (irule CL_IsTGUniverse_mem_of_subset_mem >> simp [] >>
     qexists_tac `II` >> simp []) >>
  `!j. L.Mem j DD <=> L.Mem j II /\ ~L.Mem j (f (FF j))` by
    simp [Abbr`DD`, CL_SetTheory_mem_sep] >>
  qpat_x_assum `!z. L.Mem z U ==> ?x. L.Mem x SS /\ f x = z`
    (qspec_then `DD` mp_tac) >> simp [] >> strip_tac >>
  qpat_x_assum `!b. L.Mem b SS ==> ?x. L.Mem x II /\ FF x = b`
    (qspec_then `x` mp_tac) >> simp [] >> strip_tac >>
  rename1 `FF j = x` >>
  `f (FF j) = DD` by asm_rewrite_tac [] >>
  qpat_assum `f (FF j) = DD` (fn he =>
    qpat_assum `L.Mem j II` (fn hj =>
      qpat_x_assum `!z. L.Mem z DD <=> _`
        (qspec_then `j` (mp_tac o REWRITE_RULE [he, hj])))) >>
  tautLib.TAUT_TAC
QED

Theorem CLTG_mem_image[local]:
  !L f a z. CL_SetTheory L ==>
    (L.Mem z (L.image f a) <=> ?w. L.Mem w a /\ z = f w)
Proof
  rw [CL_SetTheory_def]
QED

(* Lean: ConLeche.IsTGUniverse.image_mem  SetTheory_Derive_Universe.lean:76 *)
Theorem CL_IsTGUniverse_image_mem:
  !L U. CL_SetTheory L ==> CL_IsTGUniverse L.Mem U ==>
    !A FF. L.Mem A U ==> (!x. L.Mem x A ==> L.Mem (FF x) U) ==>
      L.Mem (L.image FF A) U
Proof
rpt strip_tac >>
  qpat_assum `CL_SetTheory L` (fn hl =>
    qpat_assum `CL_IsTGUniverse L.Mem U` (fn hu =>
      irule (Q.SPECL [`A`, `L.image FF A`, `FF`]
        (MATCH_MP (MATCH_MP CL_IsTGUniverse_covered_mem hl) hu)))) >>
  simp [CL_SetTheory_Subset_def, CLTG_mem_image] >> metis_tac []
QED

(* Lean: ConLeche.IsTGUniverse.empty_mem  SetTheory_Derive_Universe.lean:88 *)
Theorem CL_IsTGUniverse_empty_mem:
  !L U. CL_SetTheory L ==> CL_IsTGUniverse L.Mem U ==>
    !y. L.Mem y U ==> L.Mem (CL_SetTheory_empty L) U
Proof
metis_tac [CL_IsTGUniverse_mem_of_subset_mem, CL_SetTheory_empty_subset]
QED

(* Lean: ConLeche.IsTGUniverse.upair_mem  SetTheory_Derive_Universe.lean:92 *)
Theorem CL_IsTGUniverse_upair_mem:
  !L U. CL_SetTheory L ==> CL_IsTGUniverse L.Mem U ==>
    !a b y. L.Mem y U ==> L.Mem a U ==> L.Mem b U ==> L.Mem (L.upair a b) U
Proof
  rpt strip_tac >>
  `L.Mem (L.power (L.power (CL_SetTheory_empty L))) U` by
    metis_tac [CL_IsTGUniverse_empty_mem, CL_IsTGUniverse_power_mem] >>
  `!z. L.Mem z (L.upair a b) <=> z = a \/ z = b` by
    fs [CL_SetTheory_def] >>
  `CL_SetTheory_Subset L (L.upair a b) U` by
    (simp [CL_SetTheory_Subset_def] >> metis_tac []) >>
  `L.Mem (L.power (CL_SetTheory_empty L))
         (L.power (L.power (CL_SetTheory_empty L)))` by
    simp [CL_SetTheory_mem_power_iff_subset, CL_SetTheory_Subset_refl] >>
  `L.power (CL_SetTheory_empty L) <> CL_SetTheory_empty L` by
    (`L.Mem (CL_SetTheory_empty L) (L.power (CL_SetTheory_empty L))` by
       simp [CL_SetTheory_mem_power_iff_subset, CL_SetTheory_Subset_refl] >>
     metis_tac [CL_SetTheory_ne_empty_of_mem]) >>
  qpat_assum `CL_SetTheory L` (fn hl =>
    qpat_assum `CL_IsTGUniverse L.Mem U` (fn hu =>
      irule (Q.SPECL 
        [`L.power (L.power (CL_SetTheory_empty L))`, `L.upair a b`,
         `\x. if x = CL_SetTheory_empty L then a else b`]
        (MATCH_MP (MATCH_MP CL_IsTGUniverse_covered_mem hl) hu)))) >>
  simp [] >> rpt strip_tac
  >- (qexists_tac `CL_SetTheory_empty L` >>
      simp [CL_SetTheory_mem_power_iff_subset, CL_SetTheory_empty_subset])
  >- (qexists_tac `L.power (CL_SetTheory_empty L)` >> simp [])
QED

(* Lean: ConLeche.IsTGUniverse.sing_mem  SetTheory_Derive_Universe.lean:109 *)
Theorem CL_IsTGUniverse_sing_mem:
  !L U. CL_SetTheory L ==> CL_IsTGUniverse L.Mem U ==>
    !a y. L.Mem y U ==> L.Mem a U ==> L.Mem (CL_SetTheory_sing L a) U
Proof
simp [CL_SetTheory_sing_def] >> metis_tac [CL_IsTGUniverse_upair_mem]
QED

(* Lean: ConLeche.IsTGUniverse.sUnion_mem  SetTheory_Derive_Universe.lean:112 *)
Theorem CL_IsTGUniverse_sUnion_mem:
  !L U. CL_SetTheory L ==> CL_IsTGUniverse L.Mem U ==>
    !s. L.Mem s U ==> L.Mem (L.sUnion s) U
Proof
  rpt strip_tac >>
  `!z. L.Mem z (L.sUnion s) <=> ?w. L.Mem w s /\ L.Mem z w` by
    fs [CL_SetTheory_def] >>
  `!w. L.Mem w s ==> L.Mem w U` by
    metis_tac [CL_IsTGUniverse_transitive] >>
  `CL_SetTheory_Subset L (L.sUnion s) U` by
    (simp [CL_SetTheory_Subset_def] >>
     metis_tac [CL_IsTGUniverse_transitive]) >>
  drule_all CLTG_member_or_surj >> strip_tac >> simp [] >>
  `!w. L.Mem w s ==> L.Mem (L.image f w) U` by
    (rpt strip_tac >> irule CL_IsTGUniverse_image_mem >>
     simp [] >> metis_tac []) >>
  qabbrev_tac `SS = L.image (\w. L.image f w) s` >>
  `L.Mem SS U` by
    (simp [Abbr`SS`] >> irule CL_IsTGUniverse_image_mem >> simp []) >>
  `?x. L.Mem x (L.sUnion s) /\ f x = SS` by metis_tac [] >>
  `?w. L.Mem w s /\ L.Mem x w` by metis_tac [] >>
  `L.Mem SS (L.image f w)` by
    (simp [CLTG_mem_image] >> qexists_tac `x` >> simp []) >>
  `L.Mem (L.image f w) SS` by
    (simp [Abbr`SS`, CLTG_mem_image] >> qexists_tac `w` >> simp []) >>
  metis_tac [CL_SetTheory_no_two_cycle]
QED

(* Lean: ConLeche.IsTGUniverse.kpair_mem  SetTheory_Derive_Universe.lean:140 *)
Theorem CL_IsTGUniverse_kpair_mem:
  !L U. CL_SetTheory L ==> CL_IsTGUniverse L.Mem U ==>
    !a b y. L.Mem y U ==> L.Mem a U ==> L.Mem b U ==> L.Mem (CL_SetTheory_kpair L a b) U
Proof
simp [CL_SetTheory_kpair_def] >>
  metis_tac [CL_IsTGUniverse_sing_mem, CL_IsTGUniverse_upair_mem]
QED

(* Lean: ConLeche.IsTGUniverse.sep_mem  SetTheory_Derive_Universe.lean:144 *)
Theorem CL_IsTGUniverse_sep_mem:
  !L U. CL_SetTheory L ==> CL_IsTGUniverse L.Mem U ==>
    !a p. L.Mem a U ==> L.Mem (CL_SetTheory_sep L a p) U
Proof
  metis_tac [CL_IsTGUniverse_mem_of_subset_mem, CL_SetTheory_sep_subset]
QED

(* Lean: ConLeche.IsTGUniverse.famUnion_mem  SetTheory_Derive_Universe.lean:148 *)
Theorem CL_IsTGUniverse_famUnion_mem:
  !L U. CL_SetTheory L ==> CL_IsTGUniverse L.Mem U ==>
    !A FF. L.Mem A U ==> (!x. L.Mem x A ==> L.Mem (FF x) U) ==>
      L.Mem (L.sUnion (L.image FF A)) U
Proof
metis_tac [CL_IsTGUniverse_image_mem, CL_IsTGUniverse_sUnion_mem]
QED

(* Lean: ConLeche.SetTheory.univChain_mem_of_lt  SetTheory_Derive_Universe.lean:156 *)
Theorem CL_SetTheory_univChain_mem_of_lt:
  !L. CL_SetTheory L ==>
    !m n. m < n ==> L.Mem (L.univChain m) (L.univChain n)
Proof
  gen_tac >> strip_tac >> gen_tac >> Induct_on `n` >> simp [] >>
  disch_tac >>
  `m < n \/ m = n` by decide_tac >>
  `!k. L.Mem (L.univChain k) (L.univChain (SUC k))` by
    fs [CL_SetTheory_def, ADD1] >>
  `!k. CL_IsTGUniverse L.Mem (L.univChain k)` by fs [CL_SetTheory_def] >>
  metis_tac [CL_IsTGUniverse_transitive]
QED
