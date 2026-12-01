Theory CL_SetModel_Ops_1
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
  CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_SetTheory_Derive_Univ_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetModel.piR_zero  SetModel_Ops.lean:51 *)
Theorem CL_SetModel_piR_zero:
  ! (L:'V CL_SetTheory_ops) A B.
    CL_SetTheory L ==>
    CL_SetModel_piR L 0 A B = CL_SetTheory_truthVal L (!x. L.Mem x A ==> ?y. L.Mem y (B x))
Proof
simp [CL_SetModel_piR_def]
QED

(* Lean: ConLeche.SetModel.piR_pos  SetModel_Ops.lean:54 *)
Theorem CL_SetModel_piR_pos:
  ! (L:'V CL_SetTheory_ops) v.
    CL_SetTheory L ==>
    v <> 0 ==> !A B. CL_SetModel_piR L v A B = CL_SetTheory_piSet L A B
Proof
  simp [CL_SetModel_piR_def]
QED

(* Lean: ConLeche.SetModel.lamR_zero  SetModel_Ops.lean:57 *)
Theorem CL_SetModel_lamR_zero:
  ! (L:'V CL_SetTheory_ops) A FF.
    CL_SetTheory L ==>
    CL_SetModel_lamR L 0 A FF = CL_SetTheory_pt L
Proof
simp [CL_SetModel_lamR_def]
QED

(* Lean: ConLeche.SetModel.lamR_pos  SetModel_Ops.lean:59 *)
Theorem CL_SetModel_lamR_pos:
  ! (L:'V CL_SetTheory_ops) v.
    CL_SetTheory L ==>
    v <> 0 ==> !A FF. CL_SetModel_lamR L v A FF = CL_SetTheory_graph L FF A
Proof
  simp [CL_SetModel_lamR_def]
QED

(* Lean: ConLeche.SetModel.piR_congr  SetModel_Ops.lean:64 *)
Theorem CL_SetModel_piR_congr:
  ! (L:'V CL_SetTheory_ops) v A B B'.
    CL_SetTheory L ==>
    (!x. L.Mem x A ==> B x = B' x) ==> CL_SetModel_piR L v A B = CL_SetModel_piR L v A B'
Proof
rpt gen_tac >> strip_tac >> disch_tac >>
  Cases_on `v = 0` >-
    (`(!x. L.Mem x A ==> ?y. L.Mem y (B x)) =
      (!x. L.Mem x A ==> ?y. L.Mem y (B' x))` by
      (eq_tac >> rpt strip_tac >> metis_tac []) >>
     simp [CL_SetModel_piR_def]) >>
  simp [CL_SetModel_piR_def] >> irule CL_SetTheory_piSet_congr >> simp []
QED

(* Lean: ConLeche.SetModel.lamR_congr  SetModel_Ops.lean:73 *)
Theorem CL_SetModel_lamR_congr:
  ! (L:'V CL_SetTheory_ops) v A FF FF'.
    CL_SetTheory L ==>
    (!x. L.Mem x A ==> FF x = FF' x) ==> CL_SetModel_lamR L v A FF = CL_SetModel_lamR L v A FF'
Proof
  rpt gen_tac >> strip_tac >> disch_tac >>
  Cases_on `v = 0` >> simp [CL_SetModel_lamR_def] >>
  irule CL_SetTheory_graph_congr >> simp []
QED

(* Lean: ConLeche.SetModel.eq_pt_of_mem_piR_zero  SetModel_Ops.lean:92 *)
Theorem CL_SetModel_eq_pt_of_mem_piR_zero:
  ! (L:'V CL_SetTheory_ops) A f B.
    CL_SetTheory L ==>
    L.Mem f (CL_SetModel_piR L 0 A B) ==> f = CL_SetTheory_pt L
Proof
rw [CL_SetModel_piR_def] >>
  metis_tac [CL_SetTheory_eq_pt_of_mem_truthVal]
QED

(* Lean: ConLeche.SetModel.pt_mem_piR_zero  SetModel_Ops.lean:98 *)
Theorem CL_SetModel_pt_mem_piR_zero:
  ! (L:'V CL_SetTheory_ops) A B.
    CL_SetTheory L ==>
    (!x. L.Mem x A ==> ?y. L.Mem y (B x)) ==> L.Mem (CL_SetTheory_pt L) (CL_SetModel_piR L 0 A B)
Proof
  simp [CL_SetModel_piR_def] >> rpt strip_tac >>
  irule CL_SetTheory_pt_mem_truthVal >> simp []
QED

(* Lean: ConLeche.SetModel.app_mem_piR  SetModel_Ops.lean:113 *)
Theorem CL_SetModel_app_mem_piR:
  ! (L:'V CL_SetTheory_ops) v A f a B.
    CL_SetTheory L ==>
    L.Mem f (CL_SetModel_piR L v A B) ==> L.Mem a A ==>
    (v = 0 ==> !x. L.Mem x A ==> L.Mem (B x) (CL_SetTheory_univZero L)) ==> L.Mem (CL_SetTheory_app L f a) (B a)
Proof
rpt gen_tac >> rpt disch_tac >>
  Cases_on `v = 0` >-
    (`f = CL_SetTheory_pt L` by metis_tac [CL_SetModel_eq_pt_of_mem_piR_zero] >>
     `?y. L.Mem y (B a)` by
       (fs [CL_SetModel_piR_def] >> drule_all CL_SetTheory_of_mem_truthVal >>
        metis_tac []) >>
     gvs [CL_SetTheory_app_pt] >>
     metis_tac [CL_SetTheory_eq_pt_of_mem_univZero]) >>
  fs [CL_SetModel_piR_def] >> metis_tac [CL_SetTheory_app_mem_of_mem_piSet]
QED

(* Lean: ConLeche.SetModel.app_mem_piR_pos  SetModel_Ops.lean:127 *)
Theorem CL_SetModel_app_mem_piR_pos:
  ! (L:'V CL_SetTheory_ops) v A f a B.
    CL_SetTheory L ==>
    v <> 0 ==> L.Mem f (CL_SetModel_piR L v A B) ==> L.Mem a A ==> L.Mem (CL_SetTheory_app L f a) (B a)
Proof
  rw [CL_SetModel_piR_def] >> metis_tac [CL_SetTheory_app_mem_of_mem_piSet]
QED

(* Lean: ConLeche.SetModel.app_lamR_pos  SetModel_Ops.lean:132 *)
Theorem CL_SetModel_app_lamR_pos:
  ! (L:'V CL_SetTheory_ops) v A a FF.
    CL_SetTheory L ==>
    v <> 0 ==> L.Mem a A ==> CL_SetTheory_app L (CL_SetModel_lamR L v A FF) a = FF a
Proof
rw [CL_SetModel_lamR_def] >> metis_tac [CL_SetTheory_app_graph]
QED

(* Lean: ConLeche.SetModel.lamR_ne_pt  SetModel_Ops.lean:139 *)
Theorem CL_SetModel_lamR_ne_pt:
  ! (L:'V CL_SetTheory_ops) v A FF.
    CL_SetTheory L ==>
    v <> 0 ==> CL_SetModel_lamR L v A FF <> CL_SetTheory_pt L
Proof
  rw [CL_SetModel_lamR_def] >> metis_tac [CL_SetTheory_graph_ne_pt]
QED

(* Lean: ConLeche.SetModel.lamR_eq_graph_of_ne_pt  SetModel_Ops.lean:143 *)
Theorem CL_SetModel_lamR_eq_graph_of_ne_pt:
  ! (L:'V CL_SetTheory_ops) v A FF.
    CL_SetTheory L ==>
    CL_SetModel_lamR L v A FF <> CL_SetTheory_pt L ==> CL_SetModel_lamR L v A FF = CL_SetTheory_graph L FF A
Proof
rpt gen_tac >> strip_tac >> Cases_on `v = 0` >> simp [CL_SetModel_lamR_def]
QED

(* Lean: ConLeche.SetModel.piR_zero_mem_univZero  SetModel_Ops.lean:174 *)
Theorem CL_SetModel_piR_zero_mem_univZero:
  ! (L:'V CL_SetTheory_ops) A B.
    CL_SetTheory L ==>
    L.Mem (CL_SetModel_piR L 0 A B) (CL_SetTheory_univZero L)
Proof
  simp [CL_SetModel_piR_def, CL_SetTheory_truthVal_mem_univZero]
QED
