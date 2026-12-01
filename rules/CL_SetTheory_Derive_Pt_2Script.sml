Theory CL_SetTheory_Derive_Pt_2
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
  CL_SetTheory_Derive_Sep_1 CL_SetTheory_Derive_Universe_1 CL_SetTheory_Derive_Pt_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.eq_pt_of_mem_univZero  SetTheory_Derive_Pt.lean:124 *)
Theorem CL_SetTheory_eq_pt_of_mem_univZero:
  CL_SetTheory L ==>
  L.Mem TT (CL_SetTheory_univZero L) ==> L.Mem x TT ==> x = (CL_SetTheory_pt L)
Proof
  strip_tac >> fs[CL_SetTheory_mem_univZero, CL_SetTheory_Subset_def] >>
  metis_tac[CL_SetTheory_mem_unitSet_iff]
QED

(* Lean: ConLeche.SetTheory.mem_truthVal  SetTheory_Derive_Pt.lean:145 *)
Theorem CL_SetTheory_mem_truthVal:
  CL_SetTheory L ==>
  (L.Mem z (CL_SetTheory_truthVal L p) <=> p /\ z = (CL_SetTheory_pt L))
Proof
  strip_tac >> Cases_on `p` >>
  simp[CL_SetTheory_truthVal_def, CL_SetTheory_mem_unitSet_iff,
       CL_SetTheory_not_mem_empty]
QED

(* Lean: ConLeche.SetTheory.pt_mem_truthVal  SetTheory_Derive_Pt.lean:153 *)
Theorem CL_SetTheory_pt_mem_truthVal:
  CL_SetTheory L ==>
  p ==> L.Mem (CL_SetTheory_pt L) (CL_SetTheory_truthVal L p)
Proof
  simp[CL_SetTheory_mem_truthVal]
QED

(* Lean: ConLeche.SetTheory.of_mem_truthVal  SetTheory_Derive_Pt.lean:156 *)
Theorem CL_SetTheory_of_mem_truthVal:
  CL_SetTheory L ==>
  L.Mem z (CL_SetTheory_truthVal L p) ==> p
Proof
  simp[CL_SetTheory_mem_truthVal]
QED

(* Lean: ConLeche.SetTheory.eq_pt_of_mem_truthVal  SetTheory_Derive_Pt.lean:159 *)
Theorem CL_SetTheory_eq_pt_of_mem_truthVal:
  CL_SetTheory L ==>
  L.Mem z (CL_SetTheory_truthVal L p) ==> z = (CL_SetTheory_pt L)
Proof
  simp[CL_SetTheory_mem_truthVal]
QED

(* Lean: ConLeche.SetTheory.truthVal_eq_unitSet  SetTheory_Derive_Pt.lean:163 *)
Theorem CL_SetTheory_truthVal_eq_unitSet:
  CL_SetTheory L ==>
  p ==> CL_SetTheory_truthVal L p = (CL_SetTheory_unitSet L)
Proof
  simp[CL_SetTheory_truthVal_def]
QED

(* Lean: ConLeche.SetTheory.truthVal_eq_empty  SetTheory_Derive_Pt.lean:166 *)
Theorem CL_SetTheory_truthVal_eq_empty:
  CL_SetTheory L ==>
  ~p ==> CL_SetTheory_truthVal L p = (CL_SetTheory_empty L)
Proof
  simp[CL_SetTheory_truthVal_def]
QED

(* Lean: ConLeche.SetTheory.truthVal_congr  SetTheory_Derive_Pt.lean:169 *)
Theorem CL_SetTheory_truthVal_congr:
  CL_SetTheory L ==>
  (p <=> q) ==> CL_SetTheory_truthVal L p = CL_SetTheory_truthVal L q
Proof
  strip_tac >> disch_then SUBST1_TAC >> simp[]
QED

(* Lean: ConLeche.SetTheory.truthVal_mem_univZero  SetTheory_Derive_Pt.lean:175 *)
Theorem CL_SetTheory_truthVal_mem_univZero:
  CL_SetTheory L ==>
  L.Mem (CL_SetTheory_truthVal L p) (CL_SetTheory_univZero L)
Proof
  strip_tac >> Cases_on `p` >>
  simp[CL_SetTheory_truthVal_def, CL_SetTheory_mem_univZero,
       CL_SetTheory_Subset_def, CL_SetTheory_not_mem_empty]
QED

(* Lean: ConLeche.IsTGUniverse.pt_mem  SetTheory_Derive_Pt.lean:195 *)
Theorem CL_IsTGUniverse_pt_mem:
  CL_SetTheory L ==>
  CL_IsTGUniverse L.Mem U ==> L.Mem y U ==> L.Mem (CL_SetTheory_pt L) U
Proof
  rpt strip_tac >> simp[CL_SetTheory_pt_def, CL_SetTheory_ptTag_def] >>
  metis_tac[CL_IsTGUniverse_empty_mem, CL_IsTGUniverse_upair_mem,
            CL_IsTGUniverse_sing_mem]
QED

(* Lean: ConLeche.IsTGUniverse.unitSet_mem  SetTheory_Derive_Pt.lean:202 *)
Theorem CL_IsTGUniverse_unitSet_mem:
  CL_SetTheory L ==>
  CL_IsTGUniverse L.Mem U ==> L.Mem y U ==> L.Mem (CL_SetTheory_unitSet L) U
Proof
  simp[CL_SetTheory_unitSet_def] >>
  metis_tac[CL_IsTGUniverse_pt_mem, CL_IsTGUniverse_sing_mem]
QED

(* Lean: ConLeche.IsTGUniverse.univZero_mem  SetTheory_Derive_Pt.lean:206 *)
Theorem CL_IsTGUniverse_univZero_mem:
  CL_SetTheory L ==>
  CL_IsTGUniverse L.Mem U ==> L.Mem y U ==> L.Mem (CL_SetTheory_univZero L) U
Proof
  simp[CL_SetTheory_univZero_def] >>
  metis_tac[CL_IsTGUniverse_unitSet_mem, CL_IsTGUniverse_power_mem]
QED
