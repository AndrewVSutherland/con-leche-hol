Theory CL_SetModel_Ops_3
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
  CL_SetModel_Ops_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetModel.app_lamV  SetModel_Ops.lean:296 *)
Theorem CL_SetModel_app_lamV:
  ! (L:'V CL_SetTheory_ops) A a FF.
    CL_SetTheory L ==>
    L.Mem a A ==> CL_SetTheory_app L (CL_SetModel_lamV L A FF) a = FF a
Proof
  rpt strip_tac >> simp[CL_SetModel_lamV_def] >>
  Cases_on `CL_SetModel_ptN L A FF = 0`
  >- (simp[CL_SetModel_lamR_zero, CL_SetTheory_app_pt] >>
      metis_tac[CL_SetModel_ptN_eq_zero])
  >> metis_tac[CL_SetModel_app_lamR_pos]
QED

(* Lean: ConLeche.SetModel.lamV_eq_pt  SetModel_Ops.lean:303 *)
Theorem CL_SetModel_lamV_eq_pt:
  ! (L:'V CL_SetTheory_ops) A FF.
    CL_SetTheory L ==>
    (!x. L.Mem x A ==> FF x = CL_SetTheory_pt L) ==> CL_SetModel_lamV L A FF = CL_SetTheory_pt L
Proof
  simp[CL_SetModel_lamV_def] >>
  metis_tac[CL_SetModel_ptN_eq_zero, CL_SetModel_lamR_zero]
QED

(* Lean: ConLeche.SetModel.lamV_eq_graph  SetModel_Ops.lean:307 *)
Theorem CL_SetModel_lamV_eq_graph:
  ! (L:'V CL_SetTheory_ops) A FF.
    CL_SetTheory L ==>
    CL_SetModel_lamV L A FF <> CL_SetTheory_pt L ==> CL_SetModel_lamV L A FF = CL_SetTheory_graph L FF A
Proof
  simp[CL_SetModel_lamV_def, CL_SetModel_lamR_eq_graph_of_ne_pt]
QED

(* Lean: ConLeche.SetModel.lamV_ne_pt_of  SetModel_Ops.lean:318 *)
Theorem CL_SetModel_lamV_ne_pt_of:
  ! (L:'V CL_SetTheory_ops) A FF x.
    CL_SetTheory L ==>
    L.Mem x A ==> FF x <> CL_SetTheory_pt L ==> CL_SetModel_lamV L A FF <> CL_SetTheory_pt L
Proof
  rpt strip_tac >>
  metis_tac[CL_SetModel_app_lamV, CL_SetTheory_app_pt]
QED

(* Lean: ConLeche.SetModel.IsTy_piV  SetModel_Ops.lean:327 *)
Theorem CL_SetModel_IsTy_piV:
  ! (L:'V CL_SetTheory_ops) A B.
    CL_SetTheory L ==>
    CL_SetTheory_IsTy L (CL_SetModel_piV L A B)
Proof
  simp[CL_SetModel_piV_def, CL_SetModel_IsTy_piR]
QED

(* Lean: ConLeche.SetModel.mem_piSet_of_mem_piV  SetModel_Ops.lean:330 *)
Theorem CL_SetModel_mem_piSet_of_mem_piV:
  ! (L:'V CL_SetTheory_ops) A f B.
    CL_SetTheory L ==>
    L.Mem f (CL_SetModel_piV L A B) ==> f <> CL_SetTheory_pt L ==> L.Mem f (CL_SetTheory_piSet L A B)
Proof
  rpt gen_tac >> strip_tac >> simp[CL_SetModel_piV_def] >>
  Cases_on `CL_SetModel_propN L A B = 0` >> simp[CL_SetModel_piR_pos] >>
  metis_tac[CL_SetModel_eq_pt_of_mem_piR_zero]
QED

(* Lean: ConLeche.SetModel.app_mem_piV  SetModel_Ops.lean:339 *)
Theorem CL_SetModel_app_mem_piV:
  ! (L:'V CL_SetTheory_ops) A f a B.
    CL_SetTheory L ==>
    L.Mem f (CL_SetModel_piV L A B) ==> L.Mem a A ==> L.Mem (CL_SetTheory_app L f a) (B a)
Proof
  rw[CL_SetModel_piV_def] >>
  qspecl_then [`L`, `CL_SetModel_propN L A B`, `A`, `f`, `a`, `B`]
    mp_tac CL_SetModel_app_mem_piR >> simp[CL_SetModel_propN_eq_zero]
QED

(* Lean: ConLeche.SetModel.appliesTo_of_mem_piV  SetModel_Ops.lean:350 *)
Theorem CL_SetModel_appliesTo_of_mem_piV:
  ! (L:'V CL_SetTheory_ops) A f a B.
    CL_SetTheory L ==>
    L.Mem f (CL_SetModel_piV L A B) ==> CL_SetTheory_IsTy L A ==> L.Mem a A ==> CL_SetModel_AppliesTo L f a
Proof
  rw[CL_SetModel_piV_def] >> metis_tac[CL_SetModel_appliesTo_of_mem_piR]
QED

Theorem CL_SetModel_propN_nonzero_strict[local]:
  !L A B. CL_SetTheory L ==>
    CL_SetModel_propN L A B <> 0 ==>
    (!x. L.Mem x A ==> CL_SetTheory_IsTy L (B x)) ==>
    ?x. L.Mem x A /\ CL_SetTheory_Strict L (B x)
Proof
  rpt gen_tac >> strip_tac >>
  simp[CL_SetModel_propN_eq_zero, CL_SetTheory_IsTy_def] >> metis_tac[]
QED

(* Lean: ConLeche.SetModel.lamV_mem  SetModel_Ops.lean:356 *)
Theorem CL_SetModel_lamV_mem:
  ! (L:'V CL_SetTheory_ops) A FF B.
    CL_SetTheory L ==>
    (!x. L.Mem x A ==> L.Mem (FF x) (B x)) ==>
    (!x. L.Mem x A ==> CL_SetTheory_IsTy L (B x)) ==> L.Mem (CL_SetModel_lamV L A FF) (CL_SetModel_piV L A B)
Proof
  rpt gen_tac >> strip_tac >> simp[CL_SetModel_piV_def] >>
  disch_tac >> disch_tac >>
  Cases_on `CL_SetModel_propN L A B = 0`
  >- (`!x. L.Mem x A ==> L.Mem (B x) (CL_SetTheory_univZero L)` by
        metis_tac[CL_SetModel_propN_eq_zero] >>
      `CL_SetModel_ptN L A FF = 0` by
        (simp[CL_SetModel_ptN_eq_zero] >>
         metis_tac[CL_SetTheory_eq_pt_of_mem_univZero]) >>
      simp[CL_SetModel_lamV_def, CL_SetModel_lamR_zero] >>
      irule CL_SetModel_pt_mem_piR_zero >> metis_tac[]) >>
  `?x. L.Mem x A /\ CL_SetTheory_Strict L (B x)`
    by metis_tac[CL_SetModel_propN_nonzero_strict] >>
  `CL_SetModel_lamV L A FF <> CL_SetTheory_pt L` by
    metis_tac[CL_SetModel_lamV_ne_pt_of, CL_SetTheory_ne_pt_of_mem_strict] >>
  simp[CL_SetModel_piR_pos, CL_SetModel_lamV_eq_graph, CL_SetTheory_graph_mem_piSet]
QED

(* Lean: ConLeche.SetModel.lamV_eta  SetModel_Ops.lean:376 *)
Theorem CL_SetModel_lamV_eta:
  ! (L:'V CL_SetTheory_ops) A f B.
    CL_SetTheory L ==>
    L.Mem f (CL_SetModel_piV L A B) ==>
    (!x. L.Mem x A ==> CL_SetTheory_IsTy L (B x)) ==> CL_SetModel_lamV L A (\x. CL_SetTheory_app L f x) = f
Proof
  rpt strip_tac >> Cases_on `f = CL_SetTheory_pt L`
  >- gvs[CL_SetModel_lamV_eq_pt, CL_SetTheory_app_pt] >>
  `CL_SetModel_propN L A B <> 0` by
    metis_tac[CL_SetModel_piV_def, CL_SetModel_eq_pt_of_mem_piR_zero] >>
  `?x. L.Mem x A /\ CL_SetTheory_Strict L (B x)`
    by metis_tac[CL_SetModel_propN_nonzero_strict] >>
  `CL_SetTheory_app L f x <> CL_SetTheory_pt L` by
    metis_tac[CL_SetModel_app_mem_piV, CL_SetTheory_ne_pt_of_mem_strict] >>
  `CL_SetModel_lamV L A (\x. CL_SetTheory_app L f x) <> CL_SetTheory_pt L` by
    (qspecl_then [`L`, `A`, `\x. CL_SetTheory_app L f x`, `x`]
       mp_tac CL_SetModel_lamV_ne_pt_of >> simp[]) >>
  simp[CL_SetModel_lamV_eq_graph] >>
  metis_tac[CL_SetModel_mem_piSet_of_mem_piV, CL_SetTheory_eq_graph_app_of_mem_piSet]
QED

(* Lean: ConLeche.SetModel.piV_mem_univ  SetModel_Ops.lean:414 *)
Theorem CL_SetModel_piV_mem_univ:
  ! (L:'V CL_SetTheory_ops) u v A B.
    CL_SetTheory L ==>
    L.Mem A (CL_SetTheory_univ L u) ==>
    (!x. L.Mem x A ==> L.Mem (B x) (CL_SetTheory_univ L v)) ==>
    L.Mem (CL_SetModel_piV L A B) (CL_SetTheory_univ L (if v = 0 then 0 else MAX u v))
Proof
  rpt strip_tac >> simp[CL_SetModel_piV_def] >> Cases_on `v = 0`
  >- (gvs[CL_SetTheory_univ_zero] >>
      `CL_SetModel_propN L A B = 0` by simp[CL_SetModel_propN_eq_zero] >>
      simp[CL_SetTheory_univ_zero, CL_SetModel_piR_zero_mem_univZero]) >>
  simp[] >> Cases_on `CL_SetModel_propN L A B = 0`
  >- (`CL_SetTheory_Subset L (CL_SetTheory_univ L 0) (CL_SetTheory_univ L (MAX u v))` by
        simp[CL_SetTheory_univ_mono] >>
      fs[CL_SetTheory_Subset_def] >>
      metis_tac[CL_SetTheory_univ_zero, CL_SetModel_piR_zero_mem_univZero]) >>
  simp[CL_SetModel_piR_pos] >> irule CL_SetTheory_mem_univ_of_tg_strict >>
  simp[CL_SetTheory_strict_piSet] >> irule CL_IsTGUniverse_piSet_mem >>
  simp[CL_SetTheory_tg_isTGUniverse, MAX_EQ_0] >>
  `CL_SetTheory_Subset L (CL_SetTheory_tg L u) (CL_SetTheory_tg L (MAX u v))` by
    simp[CL_SetTheory_tg_mono, MAX_LE] >>
  `CL_SetTheory_Subset L (CL_SetTheory_tg L v) (CL_SetTheory_tg L (MAX u v))` by
    simp[CL_SetTheory_tg_mono, MAX_LE] >>
  fs[CL_SetTheory_Subset_def] >> metis_tac[CL_SetTheory_mem_tg_of_mem_univ]
QED
