Theory CL_SetTheory_Derive_Univ_1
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
  CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.univ_zero  SetTheory_Derive_Univ.lean:37 *)
Theorem CL_SetTheory_univ_zero:
  CL_SetTheory L ==> CL_SetTheory_univ L 0 = CL_SetTheory_univZero L
Proof
  simp [CL_SetTheory_univ_def, CL_SetTheory_tyU_zero]
QED

(* Lean: ConLeche.SetTheory.mem_tg_of_mem_univ  SetTheory_Derive_Univ.lean:39 *)
Theorem CL_SetTheory_mem_tg_of_mem_univ:
  CL_SetTheory L ==> L.Mem TT (CL_SetTheory_univ L n) ==> L.Mem TT (CL_SetTheory_tg L n)
Proof
  simp [CL_SetTheory_univ_def, CL_SetTheory_mem_tg_of_mem_tyU]
QED

(* Lean: ConLeche.SetTheory.IsTy_of_mem_univ  SetTheory_Derive_Univ.lean:42 *)
Theorem CL_SetTheory_IsTy_of_mem_univ:
  CL_SetTheory L ==> L.Mem TT (CL_SetTheory_univ L n) ==> CL_SetTheory_IsTy L TT
Proof
  rewrite_tac [CL_SetTheory_univ_def] >>
  metis_tac [CL_SetTheory_IsTy_of_mem_tyU]
QED

(* Lean: ConLeche.SetTheory.mem_univ_of_tg_strict  SetTheory_Derive_Univ.lean:48 *)
Theorem CL_SetTheory_mem_univ_of_tg_strict:
  CL_SetTheory L ==> L.Mem TT (CL_SetTheory_tg L n) ==> CL_SetTheory_Strict L TT ==>
  L.Mem TT (CL_SetTheory_univ L n)
Proof
  rewrite_tac [CL_SetTheory_univ_def] >>
  metis_tac [CL_SetTheory_mem_tyU_of_strict]
QED

(* Lean: ConLeche.SetTheory.univ_mono  SetTheory_Derive_Univ.lean:56 *)
Theorem CL_SetTheory_univ_mono:
  CL_SetTheory L ==> m <= n ==> CL_SetTheory_Subset L (CL_SetTheory_univ L m) (CL_SetTheory_univ L n)
Proof
  rewrite_tac [CL_SetTheory_univ_def] >>
  metis_tac [CL_SetTheory_tyU_mono]
QED

(* Lean: ConLeche.SetTheory.strict_univ  SetTheory_Derive_Univ.lean:77 *)
Theorem CL_SetTheory_strict_univ:
  CL_SetTheory L ==> CL_SetTheory_Strict L (CL_SetTheory_univ L n)
Proof
  rewrite_tac [CL_SetTheory_univ_def] >>
  metis_tac [CL_SetTheory_strict_tyU]
QED

(* Lean: ConLeche.SetTheory.IsTy_univ  SetTheory_Derive_Univ.lean:79 *)
Theorem CL_SetTheory_IsTy_univ:
  CL_SetTheory L ==> CL_SetTheory_IsTy L (CL_SetTheory_univ L n)
Proof
  metis_tac [CL_SetTheory_IsTy_of_strict, CL_SetTheory_strict_univ]
QED

(* Lean: ConLeche.SetTheory.univ_mem_univ  SetTheory_Derive_Univ.lean:94 *)
Theorem CL_SetTheory_univ_mem_univ:
  CL_SetTheory L ==> L.Mem (CL_SetTheory_univ L n) (CL_SetTheory_univ L (n + 1))
Proof
  rewrite_tac [CL_SetTheory_univ_def] >>
  metis_tac [CL_SetTheory_tyU_mem_tyU_succ]
QED
