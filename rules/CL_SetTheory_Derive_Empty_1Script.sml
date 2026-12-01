Theory CL_SetTheory_Derive_Empty_1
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

(* Lean: ConLeche.SetTheory.empty_exists  SetTheory_Derive_Empty.lean:24 *)
Theorem CL_SetTheory_empty_exists:
  !L : 'V CL_SetTheory_ops. CL_SetTheory L ==> ?e. !z. ~L.Mem z e
Proof
  rw [CL_SetTheory_def]
  >> ‘L.Mem (L.univChain 0) (L.univChain 1)’ by metis_tac [ADD_CLAUSES]
  >> qpat_x_assum ‘!x. (?y. L.Mem y x) ==> _’
       (qspec_then ‘L.univChain 1’ mp_tac)
  >> impl_tac >- metis_tac []
  >> disch_then (qx_choose_then ‘y’ strip_assume_tac)
  >> qexists_tac ‘y’
  >> qpat_x_assum ‘!n. CL_IsTGUniverse _ _’ (qspec_then ‘1’ mp_tac)
  >> simp [CL_IsTGUniverse_def]
  >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.not_mem_empty  SetTheory_Derive_Empty.lean:33 *)
Theorem CL_SetTheory_not_mem_empty:
  !L : 'V CL_SetTheory_ops. CL_SetTheory L ==> !z. ~L.Mem z (CL_SetTheory_empty L)
Proof
  gen_tac >> disch_tac
  >> REWRITE_TAC [CL_SetTheory_empty_def]
  >> drule_then (ACCEPT_TAC o SELECT_RULE) CL_SetTheory_empty_exists
QED

(* Lean: ConLeche.SetTheory.ne_empty_of_mem  SetTheory_Derive_Empty.lean:39 *)
Theorem CL_SetTheory_ne_empty_of_mem:
  !L : 'V CL_SetTheory_ops. CL_SetTheory L ==> !x z. L.Mem z x ==> x <> CL_SetTheory_empty L
Proof
  metis_tac [CL_SetTheory_not_mem_empty]
QED

(* Lean: ConLeche.SetTheory.empty_subset  SetTheory_Derive_Empty.lean:42 *)
Theorem CL_SetTheory_empty_subset:
  !L : 'V CL_SetTheory_ops. CL_SetTheory L ==> !x. CL_SetTheory_Subset L (CL_SetTheory_empty L) x
Proof
  simp [CL_SetTheory_Subset_def, CL_SetTheory_not_mem_empty]
QED

(* Lean: ConLeche.SetTheory.not_mem_self  SetTheory_Derive_Empty.lean:45 *)
Theorem CL_SetTheory_not_mem_self:
  !L : 'V CL_SetTheory_ops. CL_SetTheory L ==> !x. ~L.Mem x x
Proof
  rw [CL_SetTheory_def]
  >> ‘!z. L.Mem z (L.upair x x) <=> z = x’ by simp []
  >> qpat_x_assum ‘!s. (?y. L.Mem y s) ==> _’
       (qspec_then ‘L.upair x x’ mp_tac)
  >> simp []
QED

(* Lean: ConLeche.SetTheory.no_two_cycle  SetTheory_Derive_Empty.lean:58 *)
Theorem CL_SetTheory_no_two_cycle:
  !L : 'V CL_SetTheory_ops. CL_SetTheory L ==> !a b. L.Mem a b ==> L.Mem b a ==> F
Proof
  rw [CL_SetTheory_def]
  >> ‘!z. L.Mem z (L.upair a b) <=> z = a \/ z = b’ by simp []
  >> qpat_x_assum ‘!s. (?y. L.Mem y s) ==> _’
       (qspec_then ‘L.upair a b’ mp_tac)
  >> simp [EXISTS_OR_THM, LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR]
  >> disch_then (DISJ_CASES_THEN2 (qspec_then ‘b’ mp_tac) (qspec_then ‘a’ mp_tac))
  >> simp []
QED
