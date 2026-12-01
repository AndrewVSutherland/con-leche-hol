Theory CL_SetTheory_Derive_TypeU_2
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
  CL_SetTheory_Derive_TypeU_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.tyU_zero  SetTheory_Derive_TypeU.lean:200 *)
Theorem CL_SetTheory_tyU_zero:
  !L.
    CL_SetTheory L ==>
    CL_SetTheory_tyU L 0 = CL_SetTheory_univZero L
Proof
  simp[CL_SetTheory_tyU_def, CL_SetTheory_tg_zero]
QED

(* Lean: ConLeche.SetTheory.mem_tyU  SetTheory_Derive_TypeU.lean:203 *)
Theorem CL_SetTheory_mem_tyU:
  !L n TT.
    CL_SetTheory L ==>
    (L.Mem TT (CL_SetTheory_tyU L n) <=>
     L.Mem TT (CL_SetTheory_tg L n) /\ CL_SetTheory_IsTy L TT)
Proof
  rpt gen_tac >> disch_tac >> Cases_on `n = 0`
  >- (gvs[CL_SetTheory_tyU_zero, CL_SetTheory_tg_zero, CL_SetTheory_IsTy_def] >> metis_tac[])
  >> simp[CL_SetTheory_tyU_def, CL_SetTheory_mem_sep]
QED

(* Lean: ConLeche.SetTheory.mem_tg_of_mem_tyU  SetTheory_Derive_TypeU.lean:211 *)
Theorem CL_SetTheory_mem_tg_of_mem_tyU:
  !L n TT.
    CL_SetTheory L ==>
    L.Mem TT (CL_SetTheory_tyU L n) ==> L.Mem TT (CL_SetTheory_tg L n)
Proof
  simp[CL_SetTheory_mem_tyU]
QED

(* Lean: ConLeche.SetTheory.IsTy_of_mem_tyU  SetTheory_Derive_TypeU.lean:214 *)
Theorem CL_SetTheory_IsTy_of_mem_tyU:
  !L n TT.
    CL_SetTheory L ==>
    L.Mem TT (CL_SetTheory_tyU L n) ==> CL_SetTheory_IsTy L TT
Proof
  simp[CL_SetTheory_mem_tyU]
QED

(* Lean: ConLeche.SetTheory.tyU_mono  SetTheory_Derive_TypeU.lean:217 *)
Theorem CL_SetTheory_tyU_mono:
  !L m n.
    CL_SetTheory L ==>
    m <= n ==> CL_SetTheory_Subset L (CL_SetTheory_tyU L m) (CL_SetTheory_tyU L n)
Proof
  rpt strip_tac >>
  qspecl_then [`L`,`m`,`n`] mp_tac CL_SetTheory_tg_mono >>
  simp[CL_SetTheory_Subset_def, CL_SetTheory_mem_tyU] >> metis_tac[]
QED

(* Lean: ConLeche.SetTheory.mem_tyU_of_IsTy  SetTheory_Derive_TypeU.lean:232 *)
Theorem CL_SetTheory_mem_tyU_of_IsTy:
  !L n TT.
    CL_SetTheory L ==>
    L.Mem TT (CL_SetTheory_tg L n) ==> CL_SetTheory_IsTy L TT ==> L.Mem TT (CL_SetTheory_tyU L n)
Proof
  simp[CL_SetTheory_mem_tyU]
QED

(* Lean: ConLeche.SetTheory.mem_tyU_of_strict  SetTheory_Derive_TypeU.lean:235 *)
Theorem CL_SetTheory_mem_tyU_of_strict:
  !L n TT.
    CL_SetTheory L ==>
    L.Mem TT (CL_SetTheory_tg L n) ==> CL_SetTheory_Strict L TT ==> L.Mem TT (CL_SetTheory_tyU L n)
Proof
  metis_tac[CL_SetTheory_mem_tyU_of_IsTy, CL_SetTheory_IsTy_of_strict]
QED

(* Lean: ConLeche.SetTheory.strict_tyU  SetTheory_Derive_TypeU.lean:243 *)
Theorem CL_SetTheory_strict_tyU:
  !L n.
    CL_SetTheory L ==>
    CL_SetTheory_Strict L (CL_SetTheory_tyU L n)
Proof
  rpt gen_tac >> disch_tac >> Cases_on `n = 0`
  >- gvs[CL_SetTheory_tyU_zero, CL_SetTheory_strict_univZero]
  >> simp[CL_SetTheory_Strict_def] >> conj_tac
  >- (
    `L.Mem (CL_SetTheory_empty L) (CL_SetTheory_tyU L n)` by
      metis_tac[CL_SetTheory_mem_tyU_of_strict, CL_SetTheory_empty_mem_tg,
                CL_SetTheory_strict_empty] >>
    `L.Mem (CL_SetTheory_univZero L) (CL_SetTheory_tg L n)` by
      (Cases_on `n` >> gvs[ADD1, CL_SetTheory_univZero_mem_tg_succ]) >>
    `L.Mem (CL_SetTheory_univZero L) (CL_SetTheory_tyU L n)` by
      metis_tac[CL_SetTheory_mem_tyU_of_strict, CL_SetTheory_strict_univZero] >>
    `L.Mem (CL_SetTheory_unitSet L) (CL_SetTheory_univZero L)` by
      simp[CL_SetTheory_mem_univZero, CL_SetTheory_Subset_refl] >>
    `CL_SetTheory_empty L <> CL_SetTheory_univZero L` by
      metis_tac[CL_SetTheory_not_mem_empty] >>
    metis_tac[CL_SetTheory_ne_pt_of_two])
  >> metis_tac[CL_SetTheory_IsTy_of_mem_tyU, CL_SetTheory_IsTy_ne_pt]
QED

(* Lean: ConLeche.SetTheory.tyU_mem_tg_succ  SetTheory_Derive_TypeU.lean:256 *)
Theorem CL_SetTheory_tyU_mem_tg_succ:
  !L n.
    CL_SetTheory L ==>
    L.Mem (CL_SetTheory_tyU L n) (CL_SetTheory_tg L (n + 1))
Proof
  rpt gen_tac >> disch_tac >> Cases_on `n = 0`
  >- (qspecl_then [`L`,`0`] mp_tac CL_SetTheory_univZero_mem_tg_succ >>
      gvs[CL_SetTheory_tyU_zero])
  >> simp[CL_SetTheory_tyU_def] >> irule CL_IsTGUniverse_sep_mem
  >> simp[CL_SetTheory_tg_mem_tg, CL_SetTheory_tg_isTGUniverse]
QED

(* Lean: ConLeche.SetTheory.tyU_mem_tyU_succ  SetTheory_Derive_TypeU.lean:262 *)
Theorem CL_SetTheory_tyU_mem_tyU_succ:
  !L n.
    CL_SetTheory L ==>
    L.Mem (CL_SetTheory_tyU L n) (CL_SetTheory_tyU L (n + 1))
Proof
  metis_tac[CL_SetTheory_mem_tyU_of_strict, CL_SetTheory_tyU_mem_tg_succ, CL_SetTheory_strict_tyU]
QED
