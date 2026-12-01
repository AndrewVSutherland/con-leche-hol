Theory CL_Verify_InferLeaves_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_Kernel_Expr_1 CL_Kernel_Expr_2 CL_Kernel_PropWhen_1
  CL_Kernel_ExprOps_1 CL_Verify_InstLevels_1 CL_Verify_InstList_1 CL_Verify_Shift_1 CL_Verify_Shift_2
  CL_Kernel_CoreDefs_1 CL_Verify_Abstract_1 CL_Verify_Leaves_1 CL_Verify_Subst_1 CL_Verify_Subst_2
  CL_Verify_EnvWF_1 CL_Verify_InstSpine_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.LeafCond  Verify_InferLeaves.lean:87 *)
Definition CL_Expr_LeafCond_def:
  CL_Expr_LeafCond d ty e <=>
    !l. MEM l (CL_Expr_fvarLeaves e) ==> FST l = d ==> SND l = ty
End

(* Lean: ConLeche.Expr.fvarConsistent_of_leafCond  Verify_InferLeaves.lean:91 *)
Theorem CL_Expr_fvarConsistent_of_leafCond:
  !d ty e. CL_Expr_LeafCond d ty e ==> CL_Expr_fvarConsistent d ty e
Proof
  gen_tac >> gen_tac >> Induct >>
  simp [CL_Expr_LeafCond_def, CL_Expr_fvarLeaves_def, CL_Expr_fvarConsistent_def] >>
  disch_then (qspec_then `(d,e)` mp_tac) >> simp []
QED

(* Lean: ConLeche.Expr.fvarLeaves_abstract1_ne  Verify_InferLeaves.lean:122 *)
Theorem CL_Expr_fvarLeaves_abstract1_ne:
  !D e k. CL_Expr_WScoped (D + 1) e ==>
    !l. MEM l (CL_Expr_fvarLeaves (CL_Expr_abstract1 e D k)) ==>
      MEM l (CL_Expr_fvarLeaves e) /\ FST l <> D
Proof
  gen_tac >> Induct >>
  simp [CL_Expr_WScoped_def, CL_Expr_abstract1_def, CL_Expr_fvarLeaves_def]
  >~ [`CL_Expr_fvarLeaves (if _ then _ else _)`]
  >- (gen_tac >> gen_tac >> Cases_on `n = D` >>
      simp [CL_Expr_fvarLeaves_def] >> rpt strip_tac >> gvs [] >>
      drule_all CL_Expr_WScoped_leaves >> strip_tac >> decide_tac) >>
  rpt strip_tac >> metis_tac []
QED

(* Lean: ConLeche.Expr.LeavesBounded.of_not_hasFvar  Verify_InferLeaves.lean:188 *)
Theorem CL_Expr_LeavesBounded_of_not_hasFvar:
  !e. ~CL_Expr_hasFvar e ==> CL_Expr_LeavesBounded e
Proof
  rw [CL_Expr_LeavesBounded_def] >>
  imp_res_tac CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar >> fs []
QED

(* Lean: ConLeche.fvarLeaves_getAppArgs  Verify_InferLeaves.lean:194 *)
Theorem CL_fvarLeaves_getAppArgs:
  !e x. MEM x (CL_Expr_getAppArgs e) ==>
    !l. MEM l (CL_Expr_fvarLeaves x) ==> MEM l (CL_Expr_fvarLeaves e)
Proof
  Induct >> simp [CL_Expr_getAppArgs_def, CL_Expr_fvarLeaves_def] >>
  metis_tac []
QED

(* Lean: ConLeche.looseBVarsBounded_mkAppN  Verify_InferLeaves.lean:207 *)
Theorem CL_looseBVarsBounded_mkAppN:
  !k xs f. CL_Expr_looseBVarsBounded k f ==>
    (!x. MEM x xs ==> CL_Expr_looseBVarsBounded k x) ==>
    CL_Expr_looseBVarsBounded k (CL_Expr_mkAppN f xs)
Proof
  gen_tac >> Induct >>
  simp [CL_Expr_mkAppN_def] >>
  metis_tac [CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.fvarLeaves_mkAppN  Verify_InferLeaves.lean:220 *)
Theorem CL_fvarLeaves_mkAppN:
  !xs f l. MEM l (CL_Expr_fvarLeaves (CL_Expr_mkAppN f xs)) ==>
    MEM l (CL_Expr_fvarLeaves f) \/ (?x. MEM x xs /\ MEM l (CL_Expr_fvarLeaves x))
Proof
  Induct >> simp [CL_Expr_mkAppN_def] >>
  rpt gen_tac >>
  first_x_assum (qspecl_then [`CL_Expr_app f h`, `l`] mp_tac) >>
  simp [CL_Expr_fvarLeaves_def] >> metis_tac []
QED

(* Lean: ConLeche.natLitToConstructor_fvarLeaves  Verify_InferLeaves.lean:239 *)
Theorem CL_natLitToConstructor_fvarLeaves:
  !n. CL_Expr_fvarLeaves (CL_natLitToConstructor n) = []
Proof
  Cases >> simp [CL_natLitToConstructor_def, CL_Expr_fvarLeaves_def]
QED

(* Lean: ConLeche.natLitToConstructor_looseBVars  Verify_InferLeaves.lean:244 *)
Theorem CL_natLitToConstructor_looseBVars:
  !n k. CL_Expr_looseBVarsBounded k (CL_natLitToConstructor n)
Proof
  Cases >> simp [CL_natLitToConstructor_def, CL_Expr_looseBVarsBounded_def]
QED

Theorem CL_unfoldDefinition_body_no_leaves[local]:
  !env n cv value hint us.
    CL_EnvWF env /\ CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv value hint) ==>
    CL_Expr_fvarLeaves (CL_Expr_instantiateLevelParams cv.levelParams us value) = []
Proof
  rpt strip_tac >>
  irule CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar >>
  simp [CL_Expr_hasFvar_instantiateLevelParams] >>
  drule CL_Env_findQ_mem >> strip_tac >>
  fs [CL_EnvWF_def] >>
  qpat_x_assum `!c. MEM c env.consts ==> CL_ConstWF env c` drule >>
  simp [CL_ConstWF_def]
QED

(* Lean: ConLeche.unfoldDefinition_fvarLeaves  Verify_InferLeaves.lean:280 *)
Theorem CL_unfoldDefinition_fvarLeaves:
  !env. CL_EnvWF env ==>
    !e e2. CL_unfoldDefinition env e = SOME e2 ==>
      !l. MEM l (CL_Expr_fvarLeaves e2) ==> MEM l (CL_Expr_fvarLeaves e)
Proof
  rw [CL_unfoldDefinition_def, AllCaseEqs()] >> gvs [] >>
  drule CL_fvarLeaves_mkAppN >> strip_tac
  >- (imp_res_tac CL_unfoldDefinition_body_no_leaves >> fs []) >>
  metis_tac [CL_fvarLeaves_getAppArgs]
QED
