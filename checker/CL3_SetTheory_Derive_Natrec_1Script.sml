Theory CL3_SetTheory_Derive_Natrec_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Core CLT_SetTheory_Derive_Natrec CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Omega
  CLT_SetTheory_Derive_Graphs CL3_SetTheory_Derive_Omega_1 CL3_SetTheory_Derive_Omega_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.natrec_vnat  SetTheory_Derive_Natrec.lean:36 *)
Theorem CL_SetTheory_natrec_vnat:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(z:'V) (s:'V) (k:num).
       CL_SetTheory_natrec L z s (CL_SetTheory_vnat L k) = CL_SetTheory_natIter L z s k)
Proof
  rpt strip_tac >>
  SUBGOAL_THEN ``?j. CL_SetTheory_vnat (L:'V CL_SetTheory_ops) k = CL_SetTheory_vnat L j``
    (fn th => assume_tac th >> assume_tac (SELECT_RULE th)) >-
    (qexists_tac `k` >> REFL_TAC) >>
  `k = @j. CL_SetTheory_vnat L k = CL_SetTheory_vnat L j` by
    metis_tac [CL_SetTheory_vnat_inj] >>
  pop_assum (fn th => asm_simp_tac std_ss [CL_SetTheory_natrec_def, GSYM th])
QED

(* Lean: ConLeche.SetTheory.natrec_empty  SetTheory_Derive_Natrec.lean:43 *)
Theorem CL_SetTheory_natrec_empty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(z:'V) (s:'V). CL_SetTheory_natrec L z s (CL_SetTheory_empty L) = z)
Proof
  rpt strip_tac >>
  ONCE_REWRITE_TAC [GSYM (CONJUNCT1 CL_SetTheory_vnat_def)] >>
  asm_simp_tac std_ss [CL_SetTheory_natrec_vnat, CL_SetTheory_natIter_def]
QED

(* Lean: ConLeche.SetTheory.natrec_vsucc  SetTheory_Derive_Natrec.lean:48 *)
Theorem CL_SetTheory_natrec_vsucc:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(z:'V) (s:'V) (n:'V).
       L.Mem n (CL_SetTheory_omega L) ==>
       CL_SetTheory_natrec L z s (CL_SetTheory_vsucc L n) =
         CL_SetTheory_app L (CL_SetTheory_app L s n) (CL_SetTheory_natrec L z s n))
Proof
  rpt strip_tac >>
  qpat_x_assum `L.Mem n (CL_SetTheory_omega L)` mp_tac >>
  asm_simp_tac std_ss [CL_SetTheory_mem_omega_iff] >>
  DISCH_THEN (Q.X_CHOOSE_THEN `j` SUBST_ALL_TAC) >>
  ONCE_REWRITE_TAC [GSYM (CONJUNCT2 CL_SetTheory_vnat_def)] >>
  asm_simp_tac std_ss [CL_SetTheory_natrec_vnat, CL_SetTheory_natIter_def]
QED

(* Lean: ConLeche.SetTheory.natrec_mem_vsucc  SetTheory_Derive_Natrec.lean:55 *)
Theorem CL_SetTheory_natrec_mem_vsucc:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(M:'V) (z:'V) (s:'V) (n:'V).
       L.Mem z (CL_SetTheory_app L M (CL_SetTheory_empty L)) ==>
       (!(k:'V).
          L.Mem k (CL_SetTheory_omega L) ==>
          (!(ih:'V).
             L.Mem ih (CL_SetTheory_app L M k) ==>
             L.Mem (CL_SetTheory_app L (CL_SetTheory_app L s k) ih)
               (CL_SetTheory_app L M (CL_SetTheory_vsucc L k)))) ==>
       L.Mem n (CL_SetTheory_omega L) ==>
       L.Mem (CL_SetTheory_natrec L z s n) (CL_SetTheory_app L M n))
Proof
  rpt strip_tac >>
  qpat_x_assum `L.Mem n (CL_SetTheory_omega L)` mp_tac >>
  asm_simp_tac std_ss [CL_SetTheory_mem_omega_iff] >>
  DISCH_THEN (Q.X_CHOOSE_THEN `j` SUBST_ALL_TAC) >>
  asm_simp_tac std_ss [CL_SetTheory_natrec_vnat] >>
  Induct_on `j` >>
  asm_simp_tac std_ss [CL_SetTheory_natIter_def, CL_SetTheory_vnat_def] >>
  rpt strip_tac >> metis_tac [CL_SetTheory_vnat_mem_omega]
QED
