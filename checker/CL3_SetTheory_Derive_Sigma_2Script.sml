Theory CL3_SetTheory_Derive_Sigma_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Sigma CLT_SetTheory_Core CLT_SetTheory_Derive_Empty
  CLT_SetTheory_Derive_Pair CL_SetTheory_Derive_Pair_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Empty_1
  CLT_SetTheory_Derive_TypeU CL_SetTheory_Derive_Universe_1 CLT_SetTheory_Derive_Univ CL_SetTheory_Derive_Tg_1
  CL_SetTheory_Derive_Univ_1 CLT_SetTheory_Derive_Tg CL_SetTheory_Derive_TypeU_1 CL3_SetTheory_Derive_Univ_1
  CL3_SetTheory_Derive_Sigma_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.unitSetAt_zero  SetTheory_Derive_Sigma.lean:166 *)
Theorem CL_SetTheory_unitSetAt_zero:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> CL_SetTheory_unitSetAt L 0 = CL_SetTheory_unitSet L
Proof
  simp [CL_SetTheory_unitSetAt_def]
QED

(* Lean: ConLeche.SetTheory.unitSetAt_pos  SetTheory_Derive_Sigma.lean:167 *)
Theorem CL_SetTheory_unitSetAt_pos:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num). w <> 0 ==> CL_SetTheory_unitSetAt L w = CL_SetTheory_sing L (CL_SetTheory_empty L))
Proof
  simp [CL_SetTheory_unitSetAt_def]
QED

(* Lean: ConLeche.SetTheory.unitAt_zero  SetTheory_Derive_Sigma.lean:168 *)
Theorem CL_SetTheory_unitAt_zero:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> CL_SetTheory_unitAt L 0 = CL_SetTheory_pt L
Proof
  simp [CL_SetTheory_unitAt_def]
QED

(* Lean: ConLeche.SetTheory.unitAt_pos  SetTheory_Derive_Sigma.lean:169 *)
Theorem CL_SetTheory_unitAt_pos:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(w:num). w <> 0 ==> CL_SetTheory_unitAt L w = CL_SetTheory_empty L)
Proof
  simp [CL_SetTheory_unitAt_def]
QED

(* Lean: ConLeche.SetTheory.mem_unitSetAt_iff  SetTheory_Derive_Sigma.lean:171 *)
Theorem CL_SetTheory_mem_unitSetAt_iff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (z:'V). L.Mem z (CL_SetTheory_unitSetAt L w) <=> z = CL_SetTheory_unitAt L w)
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> Cases_on `w = 0` >>
  simp [CL_SetTheory_unitSetAt_zero, CL_SetTheory_unitSetAt_pos,
        CL_SetTheory_unitAt_zero, CL_SetTheory_unitAt_pos,
        CL_SetTheory_mem_unitSet_iff, CL_SetTheory_mem_sing]
QED

(* Lean: ConLeche.SetTheory.unitAt_mem_unitSetAt  SetTheory_Derive_Sigma.lean:176 *)
Theorem CL_SetTheory_unitAt_mem_unitSetAt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(w:num). L.Mem (CL_SetTheory_unitAt L w) (CL_SetTheory_unitSetAt L w))
Proof
  simp [CL_SetTheory_mem_unitSetAt_iff]
QED

(* Lean: ConLeche.SetTheory.strict_sing_empty  SetTheory_Derive_Sigma.lean:179 *)
Theorem CL_SetTheory_strict_sing_empty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> CL_SetTheory_Strict L (CL_SetTheory_sing L (CL_SetTheory_empty L))
Proof
  rw [CL_SetTheory_Strict_def, CL_SetTheory_mem_sing, CL_SetTheory_pt_ne_empty] >>
  CCONTR_TAC >> fs [] >>
  `L.Mem (CL_SetTheory_empty L) (CL_SetTheory_sing L (CL_SetTheory_empty L))`
    by simp [CL_SetTheory_mem_sing] >>
  `CL_SetTheory_empty L = CL_SetTheory_ptTag L` by metis_tac [CL_SetTheory_mem_pt] >>
  metis_tac [CL_SetTheory_empty_mem_ptTag, CL_SetTheory_not_mem_empty]
QED

(* Lean: ConLeche.SetTheory.unitSetAt_mem_univ  SetTheory_Derive_Sigma.lean:189 *)
Theorem CL_SetTheory_unitSetAt_mem_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(w:num). L.Mem (CL_SetTheory_unitSetAt L w) (CL_SetTheory_univ L w))
Proof
  gen_tac >> disch_tac >> Cases_on `w`
  >- simp [CL_SetTheory_unitSetAt_zero, CL_SetTheory_unitSet_mem_univ] >>
  simp [CL_SetTheory_unitSetAt_pos] >>
  irule CL_SetTheory_mem_univ_of_tg_strict >>
  simp [CL_SetTheory_strict_sing_empty] >>
  irule CL_IsTGUniverse_sing_mem >>
  simp [CL_SetTheory_tg_isTGUniverse, CL_SetTheory_empty_mem_tg] >>
  qexists_tac `L.univChain 1` >>
  simp [ADD1, CL_SetTheory_univChain_one_mem_tg_succ]
QED

(* Lean: ConLeche.SetTheory.Fib_unitSetAt  SetTheory_Derive_Sigma.lean:196 *)
Theorem CL_SetTheory_Fib_unitSetAt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(w:num). CL_SetTheory_Fib L (w = 0) (CL_SetTheory_unitSetAt L w))
Proof
  gen_tac >> disch_tac >> gen_tac >> Cases_on `w = 0` >>
  simp [CL_SetTheory_Fib_true, CL_SetTheory_Fib_false,
        CL_SetTheory_unitSetAt_zero, CL_SetTheory_unitSetAt_pos,
        GSYM CL_SetTheory_univ_zero, CL_SetTheory_unitSet_mem_univ,
        CL_SetTheory_strict_sing_empty]
QED
