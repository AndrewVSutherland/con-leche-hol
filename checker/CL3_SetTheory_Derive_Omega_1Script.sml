Theory CL3_SetTheory_Derive_Omega_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pair CL_SetTheory_Derive_Pair_1 CLT_SetTheory_Core CLT_SetTheory_Derive_Omega
  CLT_SetTheory_Derive_Empty CL_SetTheory_Derive_Empty_1 CL_SetTheory_Derive_Universe_1
  CL_SetTheory_Derive_Sep_1 CLT_SetTheory_Derive_Sep CL3_SetTheory_Derive_Pair_1
  CL3_SetTheory_Derive_Universe_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.mem_vsucc  SetTheory_Derive_Omega.lean:39 *)
Theorem CL_SetTheory_mem_vsucc:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(z:'V) (n:'V). L.Mem z (CL_SetTheory_vsucc L n) <=> L.Mem z n \/ z = n)
Proof
  rw [CL_SetTheory_vsucc_def, CL_SetTheory_mem_binUnion, CL_SetTheory_mem_sing]
QED

(* Lean: ConLeche.SetTheory.self_mem_vsucc  SetTheory_Derive_Omega.lean:42 *)
Theorem CL_SetTheory_self_mem_vsucc:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> (!(n:'V). L.Mem n (CL_SetTheory_vsucc L n))
Proof
  simp [CL_SetTheory_mem_vsucc]
QED

(* Lean: ConLeche.SetTheory.vsucc_ne_empty  SetTheory_Derive_Omega.lean:44 *)
Theorem CL_SetTheory_vsucc_ne_empty:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> (!(n:'V). CL_SetTheory_vsucc L n <> CL_SetTheory_empty L)
Proof
  metis_tac [CL_SetTheory_self_mem_vsucc, CL_SetTheory_ne_empty_of_mem]
QED

(* Lean: ConLeche.IsTGUniverse.inductive_self  SetTheory_Derive_Omega.lean:51 *)
Theorem CL_IsTGUniverse_inductive_self:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(U:'V) (y:'V). CL_IsTGUniverse L.Mem U ==> L.Mem y U ==> CL_SetTheory_Inductive L U)
Proof
  rw [CL_SetTheory_Inductive_def, CL_SetTheory_vsucc_def] >>
  metis_tac [CL_IsTGUniverse_empty_mem, CL_IsTGUniverse_binUnion_mem,
             CL_IsTGUniverse_sing_mem]
QED

(* Lean: ConLeche.SetTheory.univChain_one_inductive  SetTheory_Derive_Omega.lean:57 *)
Theorem CL_SetTheory_univChain_one_inductive:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> CL_SetTheory_Inductive L (L.univChain 1)
Proof
  rpt strip_tac >>
  drule_then (qspecl_then [`L.univChain 1`, `L.univChain 0`] mp_tac)
    CL_IsTGUniverse_inductive_self >>
  `L.Mem (L.univChain 0) (L.univChain 1)` by
    simp [CL_SetTheory_univChain_mem_of_lt] >>
  fs [CL_SetTheory_def]
QED

(* Lean: ConLeche.SetTheory.mem_omega  SetTheory_Derive_Omega.lean:65 *)
Theorem CL_SetTheory_mem_omega:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:'V). L.Mem n (CL_SetTheory_omega L) <=> (!(II:'V). CL_SetTheory_Inductive L II ==> L.Mem n II))
Proof
  rw [CL_SetTheory_omega_def, CL_SetTheory_mem_sep] >>
  metis_tac [CL_SetTheory_univChain_one_inductive]
QED

(* Lean: ConLeche.SetTheory.omega_subset_inductive  SetTheory_Derive_Omega.lean:69 *)
Theorem CL_SetTheory_omega_subset_inductive:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(II:'V). CL_SetTheory_Inductive L II ==> CL_SetTheory_Subset L (CL_SetTheory_omega L) II)
Proof
  rw [CL_SetTheory_Subset_def] >>
  metis_tac [CL_SetTheory_mem_omega]
QED

(* Lean: ConLeche.SetTheory.omega_inductive  SetTheory_Derive_Omega.lean:72 *)
Theorem CL_SetTheory_omega_inductive:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> CL_SetTheory_Inductive L (CL_SetTheory_omega L)
Proof
  rpt gen_tac >> disch_tac >>
  simp [CL_SetTheory_Inductive_def, CL_SetTheory_mem_omega] >>
  metis_tac [CL_SetTheory_Inductive_def]
QED

(* Lean: ConLeche.SetTheory.empty_mem_omega  SetTheory_Derive_Omega.lean:78 *)
Theorem CL_SetTheory_empty_mem_omega:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> L.Mem (CL_SetTheory_empty L) (CL_SetTheory_omega L)
Proof
  metis_tac [CL_SetTheory_omega_inductive, CL_SetTheory_Inductive_def]
QED

(* Lean: ConLeche.SetTheory.vsucc_mem_omega  SetTheory_Derive_Omega.lean:80 *)
Theorem CL_SetTheory_vsucc_mem_omega:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:'V). L.Mem n (CL_SetTheory_omega L) ==> L.Mem (CL_SetTheory_vsucc L n) (CL_SetTheory_omega L))
Proof
  metis_tac [CL_SetTheory_omega_inductive, CL_SetTheory_Inductive_def]
QED

(* Lean: ConLeche.SetTheory.vnat_mem_omega  SetTheory_Derive_Omega.lean:88 *)
Theorem CL_SetTheory_vnat_mem_omega:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(k:num). L.Mem (CL_SetTheory_vnat L k) (CL_SetTheory_omega L))
Proof
  rpt gen_tac >> disch_tac >> Induct >>
  simp [CL_SetTheory_vnat_def, CL_SetTheory_empty_mem_omega,
        CL_SetTheory_vsucc_mem_omega]
QED

(* Lean: ConLeche.SetTheory.mem_omega_iff  SetTheory_Derive_Omega.lean:92 *)
Theorem CL_SetTheory_mem_omega_iff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(n:'V). L.Mem n (CL_SetTheory_omega L) <=> (?(k:num). n = CL_SetTheory_vnat L k))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> eq_tac
  >- (disch_tac >>
      sg `CL_SetTheory_Inductive L
            (CL_SetTheory_sep L (CL_SetTheory_omega L)
              (\m. ?k. m = CL_SetTheory_vnat L k))`
      >- (simp [CL_SetTheory_Inductive_def, CL_SetTheory_mem_sep,
                CL_SetTheory_empty_mem_omega] >> conj_tac
          >- (qexists_tac `0` >> simp [CL_SetTheory_vnat_def]) >>
          rpt strip_tac >> gvs [CL_SetTheory_vsucc_mem_omega] >>
          rename1 `L.Mem (CL_SetTheory_vnat L k) (CL_SetTheory_omega L)` >>
          qexists_tac `SUC k` >> simp [CL_SetTheory_vnat_def]) >>
      imp_res_tac CL_SetTheory_omega_subset_inductive >>
      sg `L.Mem n (CL_SetTheory_sep L (CL_SetTheory_omega L)
                     (\m. ?k. m = CL_SetTheory_vnat L k))`
      >- metis_tac [CL_SetTheory_Subset_def] >>
      qpat_x_assum `L.Mem n (CL_SetTheory_sep L _ _)` mp_tac >>
      simp [CL_SetTheory_mem_sep]) >>
  metis_tac [CL_SetTheory_vnat_mem_omega]
QED

(* Lean: ConLeche.SetTheory.vnat_mem_vnat_of_lt  SetTheory_Derive_Omega.lean:106 *)
Theorem CL_SetTheory_vnat_mem_vnat_of_lt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(k:num) (l:num). k < l ==> L.Mem (CL_SetTheory_vnat L k) (CL_SetTheory_vnat L l))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> Induct_on `l` >>
  simp [CL_SetTheory_vnat_def, CL_SetTheory_mem_vsucc] >>
  rpt strip_tac >>
  `k < l \/ k = l` by decide_tac >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.vnat_inj  SetTheory_Derive_Omega.lean:115 *)
Theorem CL_SetTheory_vnat_inj:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(k:num) (l:num). CL_SetTheory_vnat L k = CL_SetTheory_vnat L l ==> k = l)
Proof
  rpt strip_tac >>
  `k < l \/ k = l \/ l < k` by decide_tac >>
  metis_tac [CL_SetTheory_vnat_mem_vnat_of_lt, CL_SetTheory_not_mem_self]
QED
