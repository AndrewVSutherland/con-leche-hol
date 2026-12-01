Theory Frag_Lib_2
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1

Theorem local_eq_pt_of_mem_univ_zero[local]:
  !(L : 'V lib) TT x. SetLib L ==>
    L.Mem TT (L.univv 0) ==> L.Mem x TT ==> x = L.pt
Proof
  rw[] >> fs[SetLib_def] >> metis_tac[]
QED

Theorem local_truthVal_mem_univ_zero[local]:
  !(L : 'V lib) p. SetLib L ==> L.Mem (SetLib_truthVal L p) (L.univv 0)
Proof
  rw[SetLib_truthVal_def] >> fs[SetLib_def] >> metis_tac[]
QED

Theorem local_not_mem_truthVal_false[local]:
  !(L : 'V lib) z. SetLib L ==> ~L.Mem z (SetLib_truthVal L F)
Proof
  rw[SetLib_truthVal_def] >> fs[SetLib_def]
QED

(* Lean: Fragment.SetLib.piR_true_mem_univ_zero  Lib.lean:274 *)
Theorem SetLib_piR_true_mem_univ_zero:
  !(L : 'V lib) A B. SetLib L ==>
    (L.Mem (SetLib_piR L T A B) (L.univv 0))
Proof
  simp[SetLib_piR_def, SetLib_piProp_def, local_truthVal_mem_univ_zero]
QED

(* Lean: Fragment.SetLib.piR_false_mem_univ  Lib.lean:279 *)
Theorem SetLib_piR_false_mem_univ:
  !(L : 'V lib) n A B. SetLib L ==>
    (n <> 0 ==> L.Mem A (L.univv n) ==>
      (!x. L.Mem x A ==> L.Mem (B x) (L.univv n)) ==>
      L.Mem (SetLib_piR L F A B) (L.univv n))
Proof
  rw[SetLib_piR_def] >> fs[SetLib_def] >> metis_tac[]
QED

(* Lean: Fragment.SetLib.Fib  Lib.lean:307 *)
Definition SetLib_Fib_def:
  SetLib_Fib (L : 'V lib) (p : bool) (X : 'V) <=>
    if p then L.Mem X (L.univv 0) else SetLib_Strict L X
End

(* Lean: Fragment.SetLib.ne_pt_of_mem_univ_zero  Lib.lean:315 *)
Theorem SetLib_ne_pt_of_mem_univ_zero:
  !(L : 'V lib) TT. SetLib L ==>
    (L.Mem TT (L.univv 0) ==> TT <> L.pt)
Proof
  rw[] >> CCONTR_TAC >> fs[] >> fs[SetLib_def]
QED

(* Lean: Fragment.SetLib.IsTy.ne_pt  Lib.lean:318 *)
Theorem SetLib_IsTy_ne_pt:
  !(L : 'V lib) TT. SetLib L ==>
    (SetLib_IsTy L TT ==> TT <> L.pt)
Proof
  rw[SetLib_IsTy_def, SetLib_Strict_def] >>
  metis_tac[SetLib_ne_pt_of_mem_univ_zero]
QED

(* Lean: Fragment.SetLib.mem_typeU_zero  Lib.lean:330 *)
Theorem SetLib_mem_typeU_zero:
  !(L : 'V lib) TT. SetLib L ==>
    (L.Mem TT (SetLib_typeU L 0) <=> L.Mem TT (L.univv 0))
Proof
  simp[SetLib_typeU_def]
QED

(* Lean: Fragment.SetLib.mem_typeU_pos  Lib.lean:333 *)
Theorem SetLib_mem_typeU_pos:
  !(L : 'V lib) n. SetLib L ==>
    (n <> 0 ==> !TT. L.Mem TT (SetLib_typeU L n) <=>
      L.Mem TT (L.univv n) /\ SetLib_IsTy L TT)
Proof
  rw[SetLib_typeU_def] >> fs[SetLib_def] >> simp[]
QED

(* Lean: Fragment.SetLib.mem_univ_of_mem_typeU  Lib.lean:338 *)
Theorem SetLib_mem_univ_of_mem_typeU:
  !(L : 'V lib) n TT. SetLib L ==>
    (L.Mem TT (SetLib_typeU L n) ==> L.Mem TT (L.univv n))
Proof
  rpt gen_tac >> Cases_on `n = 0` >>
  metis_tac[SetLib_mem_typeU_zero, SetLib_mem_typeU_pos]
QED

(* Lean: Fragment.SetLib.IsTy_of_mem_typeU  Lib.lean:343 *)
Theorem SetLib_IsTy_of_mem_typeU:
  !(L : 'V lib) n TT. SetLib L ==>
    (L.Mem TT (SetLib_typeU L n) ==> SetLib_IsTy L TT)
Proof
  rpt gen_tac >> Cases_on `n = 0` >>
  metis_tac[SetLib_mem_typeU_zero, SetLib_mem_typeU_pos, SetLib_IsTy_def]
QED

(* Lean: Fragment.SetLib.ne_pt_of_mem_strict  Lib.lean:354 *)
Theorem SetLib_ne_pt_of_mem_strict:
  !(L : 'V lib) TT x. SetLib L ==>
    (SetLib_Strict L TT ==> L.Mem x TT ==> x <> L.pt)
Proof
  rw[SetLib_Strict_def] >> metis_tac[]
QED

(* Lean: Fragment.SetLib.IsTy.eq_of_ne_pt  Lib.lean:358 *)
Theorem SetLib_IsTy_eq_of_ne_pt:
  !(L : 'V lib) TT x y. SetLib L ==>
    (SetLib_IsTy L TT ==> L.Mem x TT ==> L.Mem y TT ==>
      (x <> L.pt ==> y <> L.pt ==> x = y) ==> x = y)
Proof
  rw[SetLib_IsTy_def] >>
  metis_tac[local_eq_pt_of_mem_univ_zero, SetLib_ne_pt_of_mem_strict]
QED

(* Lean: Fragment.SetLib.pt_ne_truthVal_false  Lib.lean:367 *)
Theorem SetLib_pt_ne_truthVal_false:
  !(L : 'V lib). SetLib L ==>
    (L.pt <> SetLib_truthVal L F)
Proof
  rpt strip_tac >>
  `L.Mem (SetLib_truthVal L F) (L.univv 0)` by
    simp[local_truthVal_mem_univ_zero] >>
  metis_tac[SetLib_ne_pt_of_mem_univ_zero]
QED

(* Lean: Fragment.SetLib.exists_mem_pt  Lib.lean:373 *)
Theorem SetLib_exists_mem_pt:
  !(L : 'V lib). SetLib L ==>
    (?z. L.Mem z L.pt)
Proof
  rpt strip_tac >> CCONTR_TAC >>
  `L.pt <> SetLib_truthVal L F` by simp[SetLib_pt_ne_truthVal_false] >>
  `(!x y. (!z. L.Mem z x <=> L.Mem z y) ==> x = y)` by fs[SetLib_def] >>
  metis_tac[local_not_mem_truthVal_false]
QED

(* Lean: Fragment.SetLib.ne_pt_of_two  Lib.lean:377 *)
Theorem SetLib_ne_pt_of_two:
  !(L : 'V lib) X a b. SetLib L ==>
    (L.Mem a X ==> L.Mem b X ==> a <> b ==> X <> L.pt)
Proof
  rpt strip_tac >>
  `(!x y. L.Mem x L.pt ==> L.Mem y L.pt ==> x = y)` by fs[SetLib_def] >>
  metis_tac[]
QED

(* Lean: Fragment.SetLib.one_ne_truthVal_false  Lib.lean:380 *)
Theorem SetLib_one_ne_truthVal_false:
  !(L : 'V lib). SetLib L ==>
    (L.one <> SetLib_truthVal L F)
Proof
  rpt strip_tac >>
  `L.Mem L.pt L.one` by (fs[SetLib_def] >> simp[]) >>
  metis_tac[local_not_mem_truthVal_false]
QED
