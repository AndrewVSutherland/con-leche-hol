Theory CL3_SetTheory_Derive_TypeU_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Omega CL_SetTheory_Derive_Pt_1 CLT_SetTheory_Core
  CLT_SetTheory_Derive_Empty CL_SetTheory_Derive_Empty_1 CLT_SetTheory_Derive_TypeU CL_SetTheory_Derive_Tg_1
  CLT_SetTheory_Derive_Sep CLT_SetTheory_Derive_Tg CL_SetTheory_Derive_Sep_1 CLT_SetTheory_Derive_Pair
  CL_SetTheory_Derive_TypeU_1 CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Core_1
  CL_SetTheory_Derive_TypeU_2 CL3_SetTheory_Derive_Omega_1 CL3_SetTheory_Derive_Omega_2
  CL3_SetTheory_Derive_Tg_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.pt_not_mem_omega  SetTheory_Derive_TypeU.lean:41 *)
Theorem CL_SetTheory_pt_not_mem_omega:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> ~L.Mem (CL_SetTheory_pt L) (CL_SetTheory_omega L)
Proof
  rpt strip_tac >>
  qsuff_tac `?k. CL_SetTheory_pt L = CL_SetTheory_vnat L k`
  >- (disch_then (qx_choose_then `k` mp_tac) >>
      Cases_on `k` >- simp [CL_SetTheory_vnat_def, CL_SetTheory_pt_ne_empty] >>
      disch_tac >>
      `L.Mem (CL_SetTheory_vnat L 0) (CL_SetTheory_vnat L (SUC n))` by
        simp [CL_SetTheory_vnat_mem_vnat_of_lt] >>
      `CL_SetTheory_empty L = CL_SetTheory_ptTag L` by
        metis_tac [CL_SetTheory_vnat_def, CL_SetTheory_mem_pt] >>
      metis_tac [CL_SetTheory_empty_mem_ptTag, CL_SetTheory_not_mem_empty]) >>
  metis_tac [CL_SetTheory_mem_omega_iff]
QED

(* Lean: ConLeche.SetTheory.strictU_zero  SetTheory_Derive_TypeU.lean:77 *)
Theorem CL_SetTheory_strictU_zero:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> CL_SetTheory_strictU L 0 = CL_SetTheory_univZero L
Proof
  simp [CL_SetTheory_strictU_def, CL_SetTheory_tg_zero]
QED

(* Lean: ConLeche.SetTheory.mem_strictU_zero  SetTheory_Derive_TypeU.lean:80 *)
Theorem CL_SetTheory_mem_strictU_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(TT:'V). L.Mem TT (CL_SetTheory_strictU L 0) <=> L.Mem TT (CL_SetTheory_univZero L))
Proof
  simp [CL_SetTheory_strictU_zero]
QED

(* Lean: ConLeche.SetTheory.mem_strictU_pos  SetTheory_Derive_TypeU.lean:83 *)
Theorem CL_SetTheory_mem_strictU_pos:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num).
       n <> 0 ==>
       (!(TT:'V).
          L.Mem TT (CL_SetTheory_strictU L n) <=> L.Mem TT (CL_SetTheory_tg L n) /\ CL_SetTheory_Strict L TT))
Proof
  simp [CL_SetTheory_strictU_def, CL_SetTheory_mem_sep]
QED

(* Lean: ConLeche.SetTheory.strictU_subset_tg  SetTheory_Derive_TypeU.lean:87 *)
Theorem CL_SetTheory_strictU_subset_tg:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(n:num). CL_SetTheory_Subset L (CL_SetTheory_strictU L n) (CL_SetTheory_tg L n))
Proof
  gen_tac >> disch_tac >> gen_tac >> Cases_on `n = 0` >>
  fs [CL_SetTheory_Subset_def, CL_SetTheory_strictU_def, CL_SetTheory_mem_sep]
QED

(* Lean: ConLeche.SetTheory.mem_tg_of_mem_strictU  SetTheory_Derive_TypeU.lean:92 *)
Theorem CL_SetTheory_mem_tg_of_mem_strictU:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (TT:'V). L.Mem TT (CL_SetTheory_strictU L n) ==> L.Mem TT (CL_SetTheory_tg L n))
Proof
  metis_tac [CL_SetTheory_strictU_subset_tg, CL_SetTheory_Subset_def]
QED

(* Lean: ConLeche.SetTheory.IsTy_of_mem_strictU  SetTheory_Derive_TypeU.lean:108 *)
Theorem CL_SetTheory_IsTy_of_mem_strictU:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(n:num) (TT:'V). L.Mem TT (CL_SetTheory_strictU L n) ==> CL_SetTheory_IsTy L TT)
Proof
  gen_tac >> disch_tac >> gen_tac >> Cases_on `n = 0` >>
  simp [CL_SetTheory_IsTy_def, CL_SetTheory_mem_strictU_zero, CL_SetTheory_mem_strictU_pos]
QED

(* Lean: ConLeche.SetTheory.strict_of_kpairs  SetTheory_Derive_TypeU.lean:130 *)
Theorem CL_SetTheory_strict_of_kpairs:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(X:'V).
       (!(z:'V). L.Mem z X ==> (?(a:'V) (b:'V). z = CL_SetTheory_kpair L a b)) ==> CL_SetTheory_Strict L X)
Proof
  PURE_REWRITE_TAC [CL_SetTheory_Strict_def] >> rpt gen_tac >> disch_tac >>
  gen_tac >> disch_tac >> conj_tac
  >- (strip_tac >> fs [] >>
      metis_tac [CL_SetTheory_ptTag_mem_pt, CL_SetTheory_ptTag_ne_kpair]) >>
  metis_tac [CL_SetTheory_pt_ne_kpair]
QED

(* Lean: ConLeche.SetTheory.strict_omega  SetTheory_Derive_TypeU.lean:150 *)
Theorem CL_SetTheory_strict_omega:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> CL_SetTheory_Strict L (CL_SetTheory_omega L)
Proof
  rpt strip_tac >> simp [CL_SetTheory_Strict_def, CL_SetTheory_pt_not_mem_omega] >>
  metis_tac [CL_SetTheory_ne_pt_of_two, CL_SetTheory_empty_mem_omega,
             CL_SetTheory_vsucc_mem_omega, CL_SetTheory_vsucc_ne_empty]
QED

(* Lean: ConLeche.SetTheory.strict_sigmaPairs  SetTheory_Derive_TypeU.lean:165 *)
Theorem CL_SetTheory_strict_sigmaPairs:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(A:'V) (B:'V -> 'V). CL_SetTheory_Strict L (CL_SetTheory_sigmaPairs L A B))
Proof
  rpt strip_tac >> irule CL_SetTheory_strict_of_kpairs >> simp [] >>
  metis_tac [CL_SetTheory_mem_sigmaPairs]
QED

(* Lean: ConLeche.SetTheory.omega_mem_strictU_succ  SetTheory_Derive_TypeU.lean:180 *)
Theorem CL_SetTheory_omega_mem_strictU_succ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(n:num). L.Mem (CL_SetTheory_omega L) (CL_SetTheory_strictU L (n + 1)))
Proof
  simp [CL_SetTheory_mem_strictU_pos, CL_SetTheory_omega_mem_tg_succ,
        CL_SetTheory_strict_omega]
QED

(* Lean: ConLeche.SetTheory.empty_mem_strictU  SetTheory_Derive_TypeU.lean:184 *)
Theorem CL_SetTheory_empty_mem_strictU:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(n:num). L.Mem (CL_SetTheory_empty L) (CL_SetTheory_strictU L n))
Proof
  gen_tac >> disch_tac >> gen_tac >> Cases_on `n = 0` >>
  simp [CL_SetTheory_mem_strictU_zero, CL_SetTheory_mem_univZero,
        CL_SetTheory_empty_subset, CL_SetTheory_mem_strictU_pos,
        CL_SetTheory_empty_mem_tg, CL_SetTheory_strict_empty]
QED

(* Lean: ConLeche.SetTheory.unitSet_mem_strictU_zero  SetTheory_Derive_TypeU.lean:190 *)
Theorem CL_SetTheory_unitSet_mem_strictU_zero:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> L.Mem (CL_SetTheory_unitSet L) (CL_SetTheory_strictU L 0)
Proof
  simp [CL_SetTheory_mem_strictU_zero, CL_SetTheory_mem_univZero,
        CL_SetTheory_Subset_refl]
QED

(* Lean: ConLeche.SetTheory.strictU_subset_tyU  SetTheory_Derive_TypeU.lean:221 *)
Theorem CL_SetTheory_strictU_subset_tyU:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(n:num). CL_SetTheory_Subset L (CL_SetTheory_strictU L n) (CL_SetTheory_tyU L n))
Proof
  simp [CL_SetTheory_Subset_def, CL_SetTheory_mem_tyU] >>
  metis_tac [CL_SetTheory_mem_tg_of_mem_strictU, CL_SetTheory_IsTy_of_mem_strictU]
QED
