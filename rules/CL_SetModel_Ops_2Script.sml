Theory CL_SetModel_Ops_2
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
  CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_SetTheory_Derive_Univ_1 CL_SetModel_Ops_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetModel.Fib_piR  SetModel_Ops.lean:182 *)
Theorem CL_SetModel_Fib_piR:
  ! (L:'V CL_SetTheory_ops) v A B.
    CL_SetTheory L ==>
    CL_SetTheory_Fib L (v = 0) (CL_SetModel_piR L v A B)
Proof
  rpt gen_tac >> strip_tac >> Cases_on `v = 0` >>
  fs [CL_SetTheory_Fib_true, CL_SetTheory_Fib_false, CL_SetModel_piR_pos,
      CL_SetModel_piR_zero_mem_univZero, CL_SetTheory_strict_piSet]
QED

(* Lean: ConLeche.SetModel.IsTy_piR  SetModel_Ops.lean:189 *)
Theorem CL_SetModel_IsTy_piR:
  ! (L:'V CL_SetTheory_ops) v A B.
    CL_SetTheory L ==>
    CL_SetTheory_IsTy L (CL_SetModel_piR L v A B)
Proof
  metis_tac [CL_SetTheory_IsTy_of_Fib, CL_SetModel_Fib_piR]
QED

(* Lean: ConLeche.SetModel.appliesTo_pt  SetModel_Ops.lean:205 *)
Theorem CL_SetModel_appliesTo_pt:
  ! (L:'V CL_SetTheory_ops) a.
    CL_SetTheory L ==>
    CL_SetModel_AppliesTo L (CL_SetTheory_pt L) a
Proof
  simp [CL_SetModel_AppliesTo_def]
QED

(* Lean: ConLeche.SetModel.appliesTo_graph  SetModel_Ops.lean:207 *)
Theorem CL_SetModel_appliesTo_graph:
  ! (L:'V CL_SetTheory_ops) FF A a.
    CL_SetTheory L ==>
    (CL_SetModel_AppliesTo L (CL_SetTheory_graph L FF A) a <=> CL_SetTheory_IsTy L A /\ L.Mem a A)
Proof
  rpt gen_tac >> strip_tac >> simp [CL_SetModel_AppliesTo_def, CL_SetTheory_graph_ne_pt] >>
  eq_tac >- (strip_tac >> metis_tac [CL_SetTheory_graph_dom_unique]) >>
  strip_tac >> qexistsl_tac [`FF`, `A`] >> simp []
QED

(* Lean: ConLeche.SetModel.appliesTo_of_mem_piSet  SetModel_Ops.lean:214 *)
Theorem CL_SetModel_appliesTo_of_mem_piSet:
  ! (L:'V CL_SetTheory_ops) A f a B.
    CL_SetTheory L ==>
    L.Mem f (CL_SetTheory_piSet L A B) ==> CL_SetTheory_IsTy L A ==> L.Mem a A ==> CL_SetModel_AppliesTo L f a
Proof
  rpt strip_tac >>
  drule_all CL_SetTheory_eq_graph_app_of_mem_piSet >>
  disch_then (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
  simp [CL_SetModel_appliesTo_graph]
QED

(* Lean: ConLeche.SetModel.appliesTo_of_mem_piR  SetModel_Ops.lean:220 *)
Theorem CL_SetModel_appliesTo_of_mem_piR:
  ! (L:'V CL_SetTheory_ops) v A f a B.
    CL_SetTheory L ==>
    L.Mem f (CL_SetModel_piR L v A B) ==> CL_SetTheory_IsTy L A ==> L.Mem a A ==> CL_SetModel_AppliesTo L f a
Proof
  rpt strip_tac >> Cases_on `v = 0`
  >- (gvs [] >> mp_tac (Q.SPECL [`L`, `A`, `f`, `B`] CL_SetModel_eq_pt_of_mem_piR_zero) >>
      simp [CL_SetModel_appliesTo_pt] >> disch_then SUBST1_TAC >>
      simp [CL_SetModel_appliesTo_pt]) >>
  fs [CL_SetModel_piR_def] >>
  mp_tac (Q.SPECL [`L`, `A`, `f`, `a`, `B`] CL_SetModel_appliesTo_of_mem_piSet) >> simp []
QED

(* Lean: ConLeche.SetModel.AppliesTo.dom  SetModel_Ops.lean:228 *)
Theorem CL_SetModel_AppliesTo_dom:
  ! (L:'V CL_SetTheory_ops) A f a B.
    CL_SetTheory L ==>
    CL_SetModel_AppliesTo L f a ==> L.Mem f (CL_SetTheory_piSet L A B) ==> CL_SetTheory_IsTy L A /\ L.Mem a A
Proof
  rpt strip_tac >>
  drule_all CL_SetTheory_eq_graph_app_of_mem_piSet >>
  disch_then (fn th =>
    qpat_x_assum `CL_SetModel_AppliesTo L f a` (mp_tac o ONCE_REWRITE_RULE [GSYM th])) >>
  simp [CL_SetModel_appliesTo_graph]
QED

(* Lean: ConLeche.SetModel.AppliesTo.mem  SetModel_Ops.lean:234 *)
Theorem CL_SetModel_AppliesTo_mem:
  ! (L:'V CL_SetTheory_ops) A f a B.
    CL_SetTheory L ==>
    CL_SetModel_AppliesTo L f a ==> L.Mem f (CL_SetTheory_piSet L A B) ==> L.Mem a A
Proof
  metis_tac [CL_SetModel_AppliesTo_dom]
QED

(* Lean: ConLeche.SetModel.propN_eq_zero  SetModel_Ops.lean:267 *)
Theorem CL_SetModel_propN_eq_zero:
  ! (L:'V CL_SetTheory_ops) A B.
    CL_SetTheory L ==>
    (CL_SetModel_propN L A B = 0 <=> !x. L.Mem x A ==> L.Mem (B x) (CL_SetTheory_univZero L))
Proof
  PURE_REWRITE_TAC [CL_SetModel_propN_def] >>
  rpt gen_tac >> disch_tac >> IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.SetModel.ptN_eq_zero  SetModel_Ops.lean:272 *)
Theorem CL_SetModel_ptN_eq_zero:
  ! (L:'V CL_SetTheory_ops) A FF.
    CL_SetTheory L ==>
    (CL_SetModel_ptN L A FF = 0 <=> !x. L.Mem x A ==> FF x = CL_SetTheory_pt L)
Proof
  PURE_REWRITE_TAC [CL_SetModel_ptN_def] >>
  rpt gen_tac >> disch_tac >> IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.SetModel.propN_congr  SetModel_Ops.lean:276 *)
Theorem CL_SetModel_propN_congr:
  ! (L:'V CL_SetTheory_ops) A B B'.
    CL_SetTheory L ==>
    (!x. L.Mem x A ==> B x = B' x) ==> CL_SetModel_propN L A B = CL_SetModel_propN L A B'
Proof
  rpt strip_tac >>
  `(!x. L.Mem x A ==> L.Mem (B x) (CL_SetTheory_univZero L)) <=>
   (!x. L.Mem x A ==> L.Mem (B' x) (CL_SetTheory_univZero L))` by metis_tac [] >>
  fs [CL_SetModel_propN_def]
QED

(* Lean: ConLeche.SetModel.ptN_congr  SetModel_Ops.lean:282 *)
Theorem CL_SetModel_ptN_congr:
  ! (L:'V CL_SetTheory_ops) A FF FF'.
    CL_SetTheory L ==>
    (!x. L.Mem x A ==> FF x = FF' x) ==> CL_SetModel_ptN L A FF = CL_SetModel_ptN L A FF'
Proof
  rpt strip_tac >>
  `(!x. L.Mem x A ==> FF x = CL_SetTheory_pt L) <=>
   (!x. L.Mem x A ==> FF' x = CL_SetTheory_pt L)` by metis_tac [] >>
  fs [CL_SetModel_ptN_def]
QED

(* Lean: ConLeche.SetModel.piV_congr  SetModel_Ops.lean:288 *)
Theorem CL_SetModel_piV_congr:
  ! (L:'V CL_SetTheory_ops) A B B'.
    CL_SetTheory L ==>
    (!x. L.Mem x A ==> B x = B' x) ==> CL_SetModel_piV L A B = CL_SetModel_piV L A B'
Proof
  rpt strip_tac >>
  `CL_SetModel_propN L A B = CL_SetModel_propN L A B'` by
    metis_tac [CL_SetModel_propN_congr] >>
  fs [CL_SetModel_piV_def] >> irule CL_SetModel_piR_congr >> simp []
QED

(* Lean: ConLeche.SetModel.lamV_congr  SetModel_Ops.lean:292 *)
Theorem CL_SetModel_lamV_congr:
  ! (L:'V CL_SetTheory_ops) A FF FF'.
    CL_SetTheory L ==>
    (!x. L.Mem x A ==> FF x = FF' x) ==> CL_SetModel_lamV L A FF = CL_SetModel_lamV L A FF'
Proof
  rpt strip_tac >>
  `CL_SetModel_ptN L A FF = CL_SetModel_ptN L A FF'` by
    metis_tac [CL_SetModel_ptN_congr] >>
  fs [CL_SetModel_lamV_def] >> irule CL_SetModel_lamR_congr >> simp []
QED
