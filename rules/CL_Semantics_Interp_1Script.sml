Theory CL_Semantics_Interp_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_SetTheory_Core_1 CL_Term_Syntax_1 CL_SetTheory_Derive_Empty_1
  CL_SetTheory_Derive_Pair_1 CL_SetTheory_Derive_Sep_1 CL_SetTheory_Derive_Universe_1 CL_SetTheory_Derive_Pt_1
  CL_SetTheory_Derive_Pt_2 CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1
  CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.shiftE  Semantics_Interp.lean:70 *)
Definition CL_Semantics_shiftE_def:
  CL_Semantics_shiftE (n:num) (k:num) (rho:num -> 'V) =
    (\i. if i < k then rho i else rho (i + n))
End

(* Lean: ConLeche.Semantics.instE  Semantics_Interp.lean:74 *)
Definition CL_Semantics_instE_def:
  CL_Semantics_instE (k:num) (x:'V) (rho:num -> 'V) =
    (\i. if i < k then rho i else if i = k then x else rho (i - 1))
End

(* Lean: ConLeche.Semantics.shiftE_zero  Semantics_Interp.lean:78 *)
Theorem CL_Semantics_shiftE_zero:
  !n rho. CL_Semantics_shiftE n 0 rho = (\i. rho (i + n))
Proof
  simp [CL_Semantics_shiftE_def]
QED

(* Lean: ConLeche.Semantics.shiftE_zero_zero  Semantics_Interp.lean:82 *)
Theorem CL_Semantics_shiftE_zero_zero:
  !rho. CL_Semantics_shiftE 0 0 rho = rho
Proof
  simp [CL_Semantics_shiftE_zero, FUN_EQ_THM]
QED

(* Lean: ConLeche.Semantics.instE_zero  Semantics_Interp.lean:85 *)
Theorem CL_Semantics_instE_zero:
  !x rho. CL_Semantics_instE 0 x rho = CL_Semantics_cons x rho
Proof
  rw [FUN_EQ_THM] >> rename1 `CL_Semantics_instE 0 _ _ i = _` >>
  Cases_on `i` >>
  simp [CL_Semantics_instE_def, CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Semantics.cons_shiftE  Semantics_Interp.lean:88 *)
Theorem CL_Semantics_cons_shiftE:
  !x n k rho.
    CL_Semantics_cons x (CL_Semantics_shiftE n k rho) =
    CL_Semantics_shiftE n (k + 1) (CL_Semantics_cons x rho)
Proof
  rw [FUN_EQ_THM] >> rename1 `CL_Semantics_cons _ _ i = _` >>
  Cases_on `i` >>
  simp [CL_Semantics_shiftE_def, CL_Semantics_cons_def, GSYM ADD1, ADD_CLAUSES]
QED

(* Lean: ConLeche.Semantics.cons_instE  Semantics_Interp.lean:102 *)
Theorem CL_Semantics_cons_instE:
  !x k y rho.
    CL_Semantics_cons x (CL_Semantics_instE k y rho) =
    CL_Semantics_instE (k + 1) y (CL_Semantics_cons x rho)
Proof
  rw [FUN_EQ_THM] >> rename1 `CL_Semantics_cons _ _ i = _` >>
  Cases_on `i` >>
  simp [CL_Semantics_instE_def, CL_Semantics_cons_def, GSYM ADD1] >>
  rename1 `CL_Semantics_cons _ _ j` >> Cases_on `j` >>
  fs [CL_Semantics_cons_def] >> Cases_on `k` >> simp []
QED

(* Lean: ConLeche.Semantics.shiftE_succ_cons  Semantics_Interp.lean:119 *)
Theorem CL_Semantics_shiftE_succ_cons:
  !x k rho.
    CL_Semantics_shiftE (k + 1) 0 (CL_Semantics_cons x rho) =
    CL_Semantics_shiftE k 0 rho
Proof
  simp [CL_Semantics_shiftE_zero, FUN_EQ_THM, GSYM ADD1, ADD_CLAUSES,
        CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Semantics.interp_bvar  Semantics_Interp.lean:147 *)
Theorem CL_Semantics_interp_bvar:
  !L rho i. CL_SetTheory L ==>
    CL_Semantics_interp L rho (CL_Term_Term_bvar i) = rho i
Proof
  simp [CL_Semantics_interp_def]
QED

(* Lean: ConLeche.Semantics.interp_sort  Semantics_Interp.lean:149 *)
Theorem CL_Semantics_interp_sort:
  !L rho u. CL_SetTheory L ==>
    CL_Semantics_interp L rho (CL_Term_Term_sort u) = CL_SetTheory_univ L u
Proof
  simp [CL_Semantics_interp_def]
QED

(* Lean: ConLeche.Semantics.interp_app  Semantics_Interp.lean:153 *)
Theorem CL_Semantics_interp_app:
  !L rho f a. CL_SetTheory L ==>
    CL_Semantics_interp L rho (CL_Term_Term_app f a) =
    CL_SetTheory_app L (CL_Semantics_interp L rho f) (CL_Semantics_interp L rho a)
Proof
  simp [CL_Semantics_interp_def]
QED

(* Lean: ConLeche.Semantics.interp_lam  Semantics_Interp.lean:155 *)
Theorem CL_Semantics_interp_lam:
  !L rho A b. CL_SetTheory L ==>
    CL_Semantics_interp L rho (CL_Term_Term_lam A b) =
    CL_SetModel_lamV L (CL_Semantics_interp L rho A)
      (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) b)
Proof
  simp [CL_Semantics_interp_def]
QED

(* Lean: ConLeche.Semantics.interp_pi  Semantics_Interp.lean:158 *)
Theorem CL_Semantics_interp_pi:
  !L rho A B. CL_SetTheory L ==>
    CL_Semantics_interp L rho (CL_Term_Term_pi A B) =
    CL_SetModel_piV L (CL_Semantics_interp L rho A)
      (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) B)
Proof
  simp [CL_Semantics_interp_def]
QED

(* Lean: ConLeche.Semantics.interp_letE  Semantics_Interp.lean:161 *)
Theorem CL_Semantics_interp_letE:
  !L rho v b. CL_SetTheory L ==>
    CL_Semantics_interp L rho (CL_Term_Term_letE v b) =
    CL_Semantics_interp L (CL_Semantics_cons (CL_Semantics_interp L rho v) rho) b
Proof
  simp [CL_Semantics_interp_def]
QED
