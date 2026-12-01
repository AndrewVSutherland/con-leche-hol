Theory CL_Verify_Abstract_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_Kernel_Expr_1 CL_Kernel_Expr_2 CL_Kernel_ExprOps_1
  CL_Verify_Shift_1 CL_Verify_Shift_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.fvarConsistent  Verify_Abstract.lean:31 *)
Definition CL_Expr_fvarConsistent_def:
  (CL_Expr_fvarConsistent d ty (CL_Expr_fvar idx ty') <=> (idx = d ==> ty' = ty)) /\
  (CL_Expr_fvarConsistent d ty (CL_Expr_app f a) <=>
    CL_Expr_fvarConsistent d ty f /\ CL_Expr_fvarConsistent d ty a) /\
  (CL_Expr_fvarConsistent d ty (CL_Expr_lam t b) <=>
    CL_Expr_fvarConsistent d ty t /\ CL_Expr_fvarConsistent d ty b) /\
  (CL_Expr_fvarConsistent d ty (CL_Expr_forallE t b) <=>
    CL_Expr_fvarConsistent d ty t /\ CL_Expr_fvarConsistent d ty b) /\
  (CL_Expr_fvarConsistent d ty (CL_Expr_letE t v b) <=>
    CL_Expr_fvarConsistent d ty t /\ CL_Expr_fvarConsistent d ty v /\
    CL_Expr_fvarConsistent d ty b) /\
  (CL_Expr_fvarConsistent d ty (CL_Expr_proj s i e) <=> CL_Expr_fvarConsistent d ty e) /\
  (CL_Expr_fvarConsistent d ty e <=> T)
End

(* Lean: ConLeche.abstract1_instantiate1  Verify_Abstract.lean:40 *)
Theorem CL_abstract1_instantiate1:
  !d ty e k. CL_Expr_fvarConsistent d ty e ==>
    CL_Expr_looseBVarsBounded k e ==>
    CL_Expr_instantiate1 (CL_Expr_abstract1 e d k) (CL_Expr_fvar d ty) k = e
Proof
  gen_tac >> gen_tac >> Induct >>
  rw[CL_Expr_fvarConsistent_def, CL_Expr_looseBVarsBounded_def,
     CL_Expr_abstract1_def, CL_Expr_instantiate1_def] >>
  fs[CL_Expr_instantiate1_def] >> intLib.ARITH_TAC
QED

(* Lean: ConLeche.WScoped.abstract1  Verify_Abstract.lean:57 *)
Theorem CL_WScoped_abstract1:
  !d e k. CL_Expr_WScoped (d + 1) e ==> CL_Expr_WScoped d (CL_Expr_abstract1 e d k)
Proof
  gen_tac >> Induct >> rw[CL_Expr_WScoped_def, CL_Expr_abstract1_def] >>
  fs[CL_Expr_WScoped_def] >> intLib.ARITH_TAC
QED

(* Lean: ConLeche.looseBVarsBounded_instantiate1  Verify_Abstract.lean:69 *)
Theorem CL_looseBVarsBounded_instantiate1:
  !d ty e k. CL_Expr_looseBVarsBounded (k + 1) e ==>
    CL_Expr_looseBVarsBounded k (CL_Expr_instantiate1 e (CL_Expr_fvar d ty) k)
Proof
  gen_tac >> gen_tac >> Induct >>
  rw[CL_Expr_looseBVarsBounded_def, CL_Expr_instantiate1_def] >>
  fs[CL_Expr_looseBVarsBounded_def] >> intLib.ARITH_TAC
QED

(* Lean: ConLeche.looseBVarsBounded_abstract1  Verify_Abstract.lean:81 *)
Theorem CL_looseBVarsBounded_abstract1:
  !d e k. CL_Expr_looseBVarsBounded k e ==>
    CL_Expr_looseBVarsBounded (k + 1) (CL_Expr_abstract1 e d k)
Proof
  gen_tac >> Induct >>
  rw[CL_Expr_looseBVarsBounded_def, CL_Expr_abstract1_def] >>
  fs[CL_Expr_looseBVarsBounded_def] >> intLib.ARITH_TAC
QED
