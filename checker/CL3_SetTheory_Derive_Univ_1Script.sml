Theory CL3_SetTheory_Derive_Univ_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3TeleS
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Univ CL_SetTheory_Derive_Univ_1 CL_SetTheory_Derive_TypeU_1
  CLT_SetTheory_Core CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Omega CLT_SetTheory_Derive_Empty
  CL_SetTheory_Core_1 CL_SetTheory_Derive_Pt_1 CL3_SetTheory_Derive_TypeU_1 CL3_SetTheory_Derive_TypeU_2
  CL3_SetTheory_Derive_Pt_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.ne_pt_of_mem_univ  SetTheory_Derive_Univ.lean:45 *)
Theorem CL_SetTheory_ne_pt_of_mem_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(n:num) (TT:'V). L.Mem TT (CL_SetTheory_univ L n) ==> TT <> CL_SetTheory_pt L)
Proof
  metis_tac [CL_SetTheory_IsTy_of_mem_univ, CL_SetTheory_IsTy_ne_pt]
QED

(* Lean: ConLeche.SetTheory.mem_univ_of_mem_univZero  SetTheory_Derive_Univ.lean:52 *)
Theorem CL_SetTheory_mem_univ_of_mem_univZero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (TT:'V). L.Mem TT (CL_SetTheory_univZero L) ==> L.Mem TT (CL_SetTheory_univ L n))
Proof
  simp [CL_SetTheory_univ_def, CL_SetTheory_mem_tyU_of_mem_univZero]
QED

(* Lean: ConLeche.SetTheory.strictU_subset_univ  SetTheory_Derive_Univ.lean:59 *)
Theorem CL_SetTheory_strictU_subset_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(n:num). CL_SetTheory_Subset L (CL_SetTheory_strictU L n) (CL_SetTheory_univ L n))
Proof
  simp [CL_SetTheory_univ_def, CL_SetTheory_strictU_subset_tyU]
QED

(* Lean: ConLeche.SetTheory.mem_univ_of_mem_strictU  SetTheory_Derive_Univ.lean:62 *)
Theorem CL_SetTheory_mem_univ_of_mem_strictU:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (TT:'V). L.Mem TT (CL_SetTheory_strictU L n) ==> L.Mem TT (CL_SetTheory_univ L n))
Proof
  metis_tac [CL_SetTheory_strictU_subset_univ, CL_SetTheory_Subset_def]
QED

(* Lean: ConLeche.SetTheory.mem_strictU_of_mem_univ  SetTheory_Derive_Univ.lean:65 *)
Theorem CL_SetTheory_mem_strictU_of_mem_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (TT:'V).
       L.Mem TT (CL_SetTheory_univ L n) ==> CL_SetTheory_Strict L TT ==> L.Mem TT (CL_SetTheory_strictU L n))
Proof
  simp [CL_SetTheory_univ_def, CL_SetTheory_mem_strictU_of_strict]
QED

(* Lean: ConLeche.SetTheory.mem_strictU_of_univ  SetTheory_Derive_Univ.lean:69 *)
Theorem CL_SetTheory_mem_strictU_of_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (TT:'V).
       L.Mem TT (CL_SetTheory_univ L n) ==>
       (n <> 0 ==> CL_SetTheory_Strict L TT) ==>
       L.Mem TT (CL_SetTheory_strictU L n))
Proof
  gen_tac >> disch_tac >> gen_tac >> Cases_on `n` >>
  simp [CL_SetTheory_univ_zero, CL_SetTheory_strictU_zero] >>
  metis_tac [CL_SetTheory_mem_strictU_of_mem_univ]
QED

(* Lean: ConLeche.SetTheory.IsTy_univZero  SetTheory_Derive_Univ.lean:82 *)
Theorem CL_SetTheory_IsTy_univZero:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> CL_SetTheory_IsTy L (CL_SetTheory_univZero L)
Proof
  metis_tac [CL_SetTheory_IsTy_of_strict, CL_SetTheory_strict_univZero]
QED

(* Lean: ConLeche.SetTheory.IsTy_omega  SetTheory_Derive_Univ.lean:85 *)
Theorem CL_SetTheory_IsTy_omega:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> CL_SetTheory_IsTy L (CL_SetTheory_omega L)
Proof
  metis_tac [CL_SetTheory_IsTy_of_strict, CL_SetTheory_strict_omega]
QED

(* Lean: ConLeche.SetTheory.IsTy_empty  SetTheory_Derive_Univ.lean:88 *)
Theorem CL_SetTheory_IsTy_empty:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> CL_SetTheory_IsTy L (CL_SetTheory_empty L)
Proof
  metis_tac [CL_SetTheory_IsTy_of_strict, CL_SetTheory_strict_empty]
QED

(* Lean: ConLeche.SetTheory.IsTy_eqv  SetTheory_Derive_Univ.lean:91 *)
Theorem CL_SetTheory_IsTy_eqv:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(x:'V) (y:'V). CL_SetTheory_IsTy L (CL_SetTheory_eqv L x y))
Proof
  metis_tac [CL_SetTheory_IsTy_def, CL_SetTheory_eqv_mem_univZero]
QED

(* Lean: ConLeche.SetTheory.omega_mem_univ_succ  SetTheory_Derive_Univ.lean:96 *)
Theorem CL_SetTheory_omega_mem_univ_succ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(n:num). L.Mem (CL_SetTheory_omega L) (CL_SetTheory_univ L (n + 1)))
Proof
  metis_tac [CL_SetTheory_mem_univ_of_mem_strictU, CL_SetTheory_omega_mem_strictU_succ]
QED

(* Lean: ConLeche.SetTheory.empty_mem_univ  SetTheory_Derive_Univ.lean:99 *)
Theorem CL_SetTheory_empty_mem_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(n:num). L.Mem (CL_SetTheory_empty L) (CL_SetTheory_univ L n))
Proof
  metis_tac [CL_SetTheory_mem_univ_of_mem_strictU, CL_SetTheory_empty_mem_strictU]
QED

(* Lean: ConLeche.SetTheory.unitSet_mem_univ  SetTheory_Derive_Univ.lean:102 *)
Theorem CL_SetTheory_unitSet_mem_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(n:num). L.Mem (CL_SetTheory_unitSet L) (CL_SetTheory_univ L n))
Proof
  metis_tac [CL_SetTheory_mem_univ_of_mem_univZero, CL_SetTheory_mem_univZero,
             CL_SetTheory_Subset_refl]
QED
