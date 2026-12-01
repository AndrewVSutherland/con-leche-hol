Theory CL_Term_Subst_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_Term_Syntax_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Term.Term.lift  Term_Subst.lean:42 *)
Definition CL_Term_Term_lift_def:
  CL_Term_Term_lift e = CL_Term_Term_liftN 1 e 0
End

(* Lean: ConLeche.Term.Term.liftN_bvar  Term_Subst.lean:61 *)
Theorem CL_Term_Term_liftN_bvar:
  !n k i. CL_Term_Term_liftN n (CL_Term_Term_bvar i) k =
    CL_Term_Term_bvar (if i < k then i else i + n)
Proof
  simp [CL_Term_Term_liftN_def]
QED

(* Lean: ConLeche.Term.Term.liftN_app  Term_Subst.lean:67 *)
Theorem CL_Term_Term_liftN_app:
  !n k f a. CL_Term_Term_liftN n (CL_Term_Term_app f a) k =
    CL_Term_Term_app (CL_Term_Term_liftN n f k) (CL_Term_Term_liftN n a k)
Proof
  simp [CL_Term_Term_liftN_def]
QED

(* Lean: ConLeche.Term.Term.liftN_lam  Term_Subst.lean:69 *)
Theorem CL_Term_Term_liftN_lam:
  !n k A b. CL_Term_Term_liftN n (CL_Term_Term_lam A b) k =
    CL_Term_Term_lam (CL_Term_Term_liftN n A k) (CL_Term_Term_liftN n b (k + 1))
Proof
  simp [CL_Term_Term_liftN_def]
QED

(* Lean: ConLeche.Term.Term.liftN_pi  Term_Subst.lean:71 *)
Theorem CL_Term_Term_liftN_pi:
  !n k A B. CL_Term_Term_liftN n (CL_Term_Term_pi A B) k =
    CL_Term_Term_pi (CL_Term_Term_liftN n A k) (CL_Term_Term_liftN n B (k + 1))
Proof
  simp [CL_Term_Term_liftN_def]
QED

(* Lean: ConLeche.Term.Term.liftN_letE  Term_Subst.lean:73 *)
Theorem CL_Term_Term_liftN_letE:
  !n k v b. CL_Term_Term_liftN n (CL_Term_Term_letE v b) k =
    CL_Term_Term_letE (CL_Term_Term_liftN n v k) (CL_Term_Term_liftN n b (k + 1))
Proof
  simp [CL_Term_Term_liftN_def]
QED

(* Lean: ConLeche.Term.Term.liftN_eqE  Term_Subst.lean:75 *)
Theorem CL_Term_Term_liftN_eqE:
  !n k a b. CL_Term_Term_liftN n (CL_Term_Term_eqE a b) k =
    CL_Term_Term_eqE (CL_Term_Term_liftN n a k) (CL_Term_Term_liftN n b k)
Proof
  simp [CL_Term_Term_liftN_def]
QED

(* Lean: ConLeche.Term.Term.liftN_fst  Term_Subst.lean:77 *)
Theorem CL_Term_Term_liftN_fst:
  !n k e. CL_Term_Term_liftN n (CL_Term_Term_fst e) k =
    CL_Term_Term_fst (CL_Term_Term_liftN n e k)
Proof
  simp [CL_Term_Term_liftN_def]
QED

(* Lean: ConLeche.Term.Term.liftN_snd  Term_Subst.lean:79 *)
Theorem CL_Term_Term_liftN_snd:
  !n k e. CL_Term_Term_liftN n (CL_Term_Term_snd e) k =
    CL_Term_Term_snd (CL_Term_Term_liftN n e k)
Proof
  simp [CL_Term_Term_liftN_def]
QED

(* Lean: ConLeche.Term.Term.inst_bvar  Term_Subst.lean:83 *)
Theorem CL_Term_Term_inst_bvar:
  !a k i. CL_Term_Term_inst (CL_Term_Term_bvar i) a k =
    if i < k then CL_Term_Term_bvar i else if i = k then CL_Term_Term_liftN k a 0 else CL_Term_Term_bvar (i - 1)
Proof
  simp [CL_Term_Term_inst_def]
QED

(* Lean: ConLeche.Term.Term.inst_app  Term_Subst.lean:91 *)
Theorem CL_Term_Term_inst_app:
  !a k f b. CL_Term_Term_inst (CL_Term_Term_app f b) a k =
    CL_Term_Term_app (CL_Term_Term_inst f a k) (CL_Term_Term_inst b a k)
Proof
  simp [CL_Term_Term_inst_def]
QED

(* Lean: ConLeche.Term.Term.inst_lam  Term_Subst.lean:93 *)
Theorem CL_Term_Term_inst_lam:
  !a k A b. CL_Term_Term_inst (CL_Term_Term_lam A b) a k =
    CL_Term_Term_lam (CL_Term_Term_inst A a k) (CL_Term_Term_inst b a (k + 1))
Proof
  simp [CL_Term_Term_inst_def]
QED

(* Lean: ConLeche.Term.Term.inst_pi  Term_Subst.lean:95 *)
Theorem CL_Term_Term_inst_pi:
  !a k A B. CL_Term_Term_inst (CL_Term_Term_pi A B) a k =
    CL_Term_Term_pi (CL_Term_Term_inst A a k) (CL_Term_Term_inst B a (k + 1))
Proof
  simp [CL_Term_Term_inst_def]
QED

(* Lean: ConLeche.Term.Term.inst_letE  Term_Subst.lean:97 *)
Theorem CL_Term_Term_inst_letE:
  !a k v b. CL_Term_Term_inst (CL_Term_Term_letE v b) a k =
    CL_Term_Term_letE (CL_Term_Term_inst v a k) (CL_Term_Term_inst b a (k + 1))
Proof
  simp [CL_Term_Term_inst_def]
QED

(* Lean: ConLeche.Term.Term.inst_eqE  Term_Subst.lean:99 *)
Theorem CL_Term_Term_inst_eqE:
  !a k b c. CL_Term_Term_inst (CL_Term_Term_eqE b c) a k =
    CL_Term_Term_eqE (CL_Term_Term_inst b a k) (CL_Term_Term_inst c a k)
Proof
  simp [CL_Term_Term_inst_def]
QED
