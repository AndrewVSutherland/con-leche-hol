Theory CL_SetTheory_Derive_Tg_1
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

Theorem tg_chain_universe[local]:
  !L n. CL_SetTheory L ==> CL_IsTGUniverse L.Mem (L.univChain n)
Proof
  simp [CL_SetTheory_def]
QED

(* Lean: ConLeche.SetTheory.tg_zero  SetTheory_Derive_Tg.lean:45 *)
Theorem CL_SetTheory_tg_zero:
  !L. CL_SetTheory L ==> CL_SetTheory_tg L 0 = CL_SetTheory_univZero L
Proof
  simp [CL_SetTheory_tg_def]
QED

(* Lean: ConLeche.SetTheory.tg_isTGUniverse  SetTheory_Derive_Tg.lean:47 *)
Theorem CL_SetTheory_tg_isTGUniverse:
  !L n. CL_SetTheory L ==> n <> 0 ==> CL_IsTGUniverse L.Mem (CL_SetTheory_tg L n)
Proof
  gen_tac >> Cases_on `n` >> simp [CL_SetTheory_tg_def, tg_chain_universe]
QED

(* Lean: ConLeche.SetTheory.univChain_one_mem_tg_succ  SetTheory_Derive_Tg.lean:53 *)
Theorem CL_SetTheory_univChain_one_mem_tg_succ:
  !L n. CL_SetTheory L ==> L.Mem (L.univChain 1) (CL_SetTheory_tg L (n + 1))
Proof
  rw [GSYM ADD1, CL_SetTheory_tg_def] >>
  irule CL_SetTheory_univChain_mem_of_lt >> simp [] >> decide_tac
QED

(* Lean: ConLeche.SetTheory.tg_mem_tg  SetTheory_Derive_Tg.lean:57 *)
Theorem CL_SetTheory_tg_mem_tg:
  !L n. CL_SetTheory L ==> L.Mem (CL_SetTheory_tg L n) (CL_SetTheory_tg L (n + 1))
Proof
  gen_tac >> Cases_on `n` >> rw [GSYM ADD1, CL_SetTheory_tg_def]
  >- (PURE_REWRITE_TAC [ONE, CL_SetTheory_tg_def] >> simp [] >>
      `L.Mem (L.univChain 0) (L.univChain 1)` by
        simp [CL_SetTheory_univChain_mem_of_lt] >>
      `L.Mem (L.univChain 1) (L.univChain 2)` by
        simp [CL_SetTheory_univChain_mem_of_lt] >>
      `L.Mem (CL_SetTheory_univZero L) (L.univChain 1)` by
        (irule CL_IsTGUniverse_univZero_mem >>
         simp [tg_chain_universe] >> qexists_tac `L.univChain 0` >> simp []) >>
      irule CL_IsTGUniverse_transitive >> simp [tg_chain_universe] >>
      qexists_tac `L.univChain 1` >> simp []) >>
  irule CL_SetTheory_univChain_mem_of_lt >> simp [] >> decide_tac
QED

(* Lean: ConLeche.SetTheory.tg_subset_succ  SetTheory_Derive_Tg.lean:64 *)
Theorem CL_SetTheory_tg_subset_succ:
  !L n. CL_SetTheory L ==> CL_SetTheory_Subset L (CL_SetTheory_tg L n) (CL_SetTheory_tg L (n + 1))
Proof
  rw [] >> irule CL_IsTGUniverse_subset_of_mem >>
  simp [CL_SetTheory_tg_isTGUniverse, CL_SetTheory_tg_mem_tg]
QED

(* Lean: ConLeche.SetTheory.tg_mono  SetTheory_Derive_Tg.lean:67 *)
Theorem CL_SetTheory_tg_mono:
  !L m n. CL_SetTheory L ==> m <= n ==> CL_SetTheory_Subset L (CL_SetTheory_tg L m) (CL_SetTheory_tg L n)
Proof
  gen_tac >> gen_tac >> Induct_on `n`
  >- (rw [] >> gvs [CL_SetTheory_Subset_refl]) >>
  rpt strip_tac >> Cases_on `m = SUC n` >> gvs [CL_SetTheory_Subset_refl] >>
  `m <= n` by decide_tac >>
  `CL_SetTheory_Subset L (CL_SetTheory_tg L m) (CL_SetTheory_tg L n)` by
    (first_x_assum irule >> simp []) >>
  irule CL_SetTheory_Subset_trans >> simp [] >>
  qexists_tac `CL_SetTheory_tg L n` >> simp [ADD1, CL_SetTheory_tg_subset_succ]
QED

(* Lean: ConLeche.SetTheory.empty_mem_tg  SetTheory_Derive_Tg.lean:78 *)
Theorem CL_SetTheory_empty_mem_tg:
  !L n. CL_SetTheory L ==> L.Mem (CL_SetTheory_empty L) (CL_SetTheory_tg L n)
Proof
  gen_tac >> Cases_on `n` >> strip_tac
  >- simp [CL_SetTheory_tg_def, CL_SetTheory_mem_univZero, CL_SetTheory_empty_subset] >>
  irule CL_IsTGUniverse_empty_mem >>
  simp [ADD1, CL_SetTheory_tg_isTGUniverse] >>
  qexists_tac `L.univChain 1` >> simp [CL_SetTheory_univChain_one_mem_tg_succ]
QED
