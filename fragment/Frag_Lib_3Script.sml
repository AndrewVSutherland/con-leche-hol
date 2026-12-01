Theory Frag_Lib_3
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2

(* Lean: Fragment.SetLib.univ_zero_ne_pt  Lib.lean:386 *)
Theorem SetLib_univ_zero_ne_pt:
  !(L : 'V lib). SetLib L ==>
    (L.univv 0 <> L.pt)
Proof
  metis_tac[SetLib_ne_pt_of_two, SetLib_one_mem_univ_zero,
    SetLib_truthVal_mem_univ_zero, SetLib_one_ne_truthVal_false]
QED

(* Lean: Fragment.SetLib.strict_univ_zero  Lib.lean:389 *)
Theorem SetLib_strict_univ_zero:
  !(L : 'V lib). SetLib L ==>
    (SetLib_Strict L (L.univv 0))
Proof
  rpt strip_tac >> simp[SetLib_Strict_def, SetLib_univ_zero_ne_pt] >>
  fs[SetLib_def]
QED

(* Lean: Fragment.SetLib.strict_truthVal_false  Lib.lean:391 *)
Theorem SetLib_strict_truthVal_false:
  !(L : 'V lib). SetLib L ==>
    (SetLib_Strict L (SetLib_truthVal L F))
Proof
  simp[SetLib_Strict_def] >> metis_tac[SetLib_pt_ne_truthVal_false,
    SetLib_of_mem_truthVal]
QED

(* Lean: Fragment.SetLib.strict_typeU  Lib.lean:394 *)
Theorem SetLib_strict_typeU:
  !(L : 'V lib) n. SetLib L ==>
    (SetLib_Strict L (SetLib_typeU L n))
Proof
  rpt gen_tac >> strip_tac >> Cases_on `n = 0` >-
    gvs[SetLib_typeU_def, SetLib_strict_univ_zero] >>
  `!x. L.Mem x (SetLib_typeU L n) <=>
       L.Mem x (L.univv n) /\ SetLib_IsTy L x` by
    metis_tac[SetLib_mem_typeU_pos] >>
  simp[SetLib_Strict_def] >> conj_tac >-
   (`L.Mem (SetLib_truthVal L F) (L.univv 0)` by
      simp[SetLib_truthVal_mem_univ_zero] >>
    `L.Mem (L.univv 0) (L.univv 1)` by
      (fs[SetLib_def] >> qpat_x_assum `!k. L.Mem (L.univv k) (L.univv (k + 1))` (qspec_then `0` mp_tac) >> simp[]) >>
    `1 <= n` by decide_tac >>
    `L.Mem (SetLib_truthVal L F) (SetLib_typeU L n)` by
      (simp[SetLib_IsTy_def, SetLib_strict_truthVal_false] >>
       fs[SetLib_def] >> metis_tac[ZERO_LESS_EQ]) >>
    `L.Mem (L.univv 0) (SetLib_typeU L n)` by
      (simp[SetLib_IsTy_def, SetLib_strict_univ_zero] >>
       fs[SetLib_def] >> metis_tac[]) >>
    `SetLib_truthVal L F <> L.univv 0` by
      metis_tac[SetLib_one_mem_univ_zero, SetLib_of_mem_truthVal] >>
    metis_tac[SetLib_ne_pt_of_two]) >>
  metis_tac[SetLib_IsTy_ne_pt]
QED

(* Lean: Fragment.SetLib.IsTy_typeU  Lib.lean:410 *)
Theorem SetLib_IsTy_typeU:
  !(L : 'V lib) n. SetLib L ==>
    (SetLib_IsTy L (SetLib_typeU L n))
Proof
  simp[SetLib_IsTy_def, SetLib_strict_typeU]
QED

(* Lean: Fragment.SetLib.typeU_mem_typeU_succ  Lib.lean:412 *)
Theorem SetLib_typeU_mem_typeU_succ:
  !(L : 'V lib) n. SetLib L ==>
    (L.Mem (SetLib_typeU L n) (SetLib_typeU L (n + 1)))
Proof
  rpt gen_tac >> strip_tac >>
  `n + 1 <> 0` by decide_tac >>
  drule_then (qspec_then `n + 1` mp_tac) SetLib_mem_typeU_pos >>
  simp[SetLib_IsTy_typeU] >> disch_then kall_tac >>
  `L.Mem (L.univv n) (L.univv (n + 1))` by
    (fs[SetLib_def] >> metis_tac[]) >>
  Cases_on `n = 0` >> gvs[SetLib_typeU_def] >>
  fs[SetLib_def] >> metis_tac[]
QED

(* Lean: Fragment.SetLib.strict_piSet  Lib.lean:420 *)
Theorem SetLib_strict_piSet:
  !(L : 'V lib) A B. SetLib L ==>
    (SetLib_Strict L (L.piSet A B))
Proof
  rw[SetLib_Strict_def] >>
  `!f. L.Mem f (L.piSet A B) ==> L.graph (L.app f) A = f` by
    (fs[SetLib_def] >> metis_tac[]) >>
  `?z. L.Mem z L.pt` by metis_tac[SetLib_exists_mem_pt] >>
  fs[SetLib_def] >> metis_tac[]
QED

(* Lean: Fragment.SetLib.IsTy_piR  Lib.lean:431 *)
Theorem SetLib_IsTy_piR:
  !(L : 'V lib) p A B. SetLib L ==>
    (SetLib_IsTy L (SetLib_piR L p A B))
Proof
  rpt gen_tac >> strip_tac >> Cases_on `p` >-
    simp[SetLib_IsTy_def, SetLib_piR_true_mem_univ_zero] >>
  simp[SetLib_piR_def, SetLib_IsTy_def, SetLib_strict_piSet]
QED

(* Lean: Fragment.SetLib.AppliesTo  Lib.lean:449 *)
Definition SetLib_AppliesTo_def:
  SetLib_AppliesTo (L : 'V lib) (f : 'V) (a : 'V) <=>
    f = L.pt \/ ?FF A. f = L.graph FF A /\ SetLib_IsTy L A /\ L.Mem a A
End

(* Lean: Fragment.SetLib.appliesTo_pt  Lib.lean:454 *)
Theorem SetLib_appliesTo_pt:
  !(L : 'V lib) a. SetLib L ==>
    (SetLib_AppliesTo L L.pt a)
Proof
  simp[SetLib_AppliesTo_def]
QED

(* Lean: Fragment.SetLib.appliesTo_graph  Lib.lean:456 *)
Theorem SetLib_appliesTo_graph:
  !(L : 'V lib) FF A a. SetLib L ==>
    (SetLib_AppliesTo L (L.graph FF A) a <=> SetLib_IsTy L A /\ L.Mem a A)
Proof
  rw[SetLib_AppliesTo_def, SetLib_def] >> metis_tac[]
QED

(* Lean: Fragment.SetLib.appliesTo_of_mem_piSet  Lib.lean:463 *)
Theorem SetLib_appliesTo_of_mem_piSet:
  !(L : 'V lib) A f a B. SetLib L ==>
    (L.Mem f (L.piSet A B) ==> SetLib_IsTy L A ==> L.Mem a A ==>
      SetLib_AppliesTo L f a)
Proof
  rpt strip_tac >>
  `L.graph (L.app f) A = f` by (fs[SetLib_def] >> metis_tac[]) >>
  qpat_x_assum `L.graph (L.app f) A = f`
    (fn th => ONCE_REWRITE_TAC[GSYM th]) >>
  simp[SetLib_appliesTo_graph]
QED

(* Lean: Fragment.SetLib.appliesTo_of_mem_piR  Lib.lean:469 *)
Theorem SetLib_appliesTo_of_mem_piR:
  !(L : 'V lib) p A f a B. SetLib L ==>
    (L.Mem f (SetLib_piR L p A B) ==> SetLib_IsTy L A ==> L.Mem a A ==>
      SetLib_AppliesTo L f a)
Proof
  rpt gen_tac >> strip_tac >> Cases_on `p` >-
    metis_tac[SetLib_eq_pt_of_mem_piR_true, SetLib_appliesTo_pt] >>
  simp[SetLib_piR_def] >> metis_tac[SetLib_appliesTo_of_mem_piSet]
QED

(* Lean: Fragment.SetLib.AppliesTo.dom  Lib.lean:477 *)
Theorem SetLib_AppliesTo_dom:
  !(L : 'V lib) A f a B. SetLib L ==>
    (SetLib_AppliesTo L f a ==> L.Mem f (L.piSet A B) ==>
      SetLib_IsTy L A /\ L.Mem a A)
Proof
  rpt strip_tac >>
  `L.graph (L.app f) A = f` by (fs[SetLib_def] >> metis_tac[]) >>
  qpat_x_assum `L.graph (L.app f) A = f` (fn th =>
    qpat_x_assum `SetLib_AppliesTo L f a`
      (mp_tac o ONCE_REWRITE_RULE[GSYM th])) >>
  simp[SetLib_appliesTo_graph]
QED

(* Lean: Fragment.SetLib.AppliesTo.mem  Lib.lean:483 *)
Theorem SetLib_AppliesTo_mem:
  !(L : 'V lib) A f a B. SetLib L ==>
    (SetLib_AppliesTo L f a ==> L.Mem f (L.piSet A B) ==> L.Mem a A)
Proof
  metis_tac[SetLib_AppliesTo_dom]
QED
