Theory CL_EvalLemmas
Ancestors list string arithmetic CLT_Prelude

(* Untrusted: computation rules for the abstract Char type, used by eval.sml (and useful to the proof workers). *)
Theorem CL_Char_toNat_ofNatAux:
  !n. n < 55296 \/ 57343 < n /\ n < 1114112 ==> CL_Char_toNat (CL_Char_ofNatAux n) = n
Proof
  rw [] >> irule (iffLR (BETA_RULE (CONJUNCT2 CL_Char_bij))) >> simp []
QED

Theorem CL_Char_toNat_ofNat:
  !n. CL_Char_toNat (CL_Char_ofNat n) = if n < 55296 \/ 57343 < n /\ n < 1114112 then n else 0
Proof
  rw [CL_Char_ofNat_def] >> gvs [] >> simp [CL_Char_toNat_ofNatAux]
QED

Theorem CL_Char_ofNat_11:
  !m n. (m < 55296 \/ 57343 < m /\ m < 1114112) /\ (n < 55296 \/ 57343 < n /\ n < 1114112) ==>
        (CL_Char_ofNat m = CL_Char_ofNat n <=> m = n)
Proof
  rpt gen_tac >> disch_then (fn th => assume_tac (CONJUNCT1 th) >> assume_tac (CONJUNCT2 th)) >>
  eq_tac >> simp [] >> disch_tac >>
  ‘CL_Char_toNat (CL_Char_ofNat m) = m /\ CL_Char_toNat (CL_Char_ofNat n) = n’ by asm_simp_tac std_ss [CL_Char_toNat_ofNat] >>
  metis_tac []
QED

Theorem CL_Str_11:
  !s t. CL_Str s = CL_Str t <=> s = t
Proof
  Induct >> Cases_on ‘t’ >> fs [CL_Str_def] >> rw [] >>
  ‘ORD h < 256 /\ ORD h' < 256’ by simp [ORD_BOUND] >>
  simp [CL_Char_ofNat_11, ORD_11]
QED

Theorem CL_Char_ofNat_eq:
  !m n. CL_Char_ofNat m = CL_Char_ofNat n <=>
        (if m < 55296 \/ 57343 < m /\ m < 1114112 then m else 0) =
        (if n < 55296 \/ 57343 < n /\ n < 1114112 then n else 0)
Proof
  rpt gen_tac >> eq_tac
  >- (disch_tac >>
      ‘CL_Char_toNat (CL_Char_ofNat m) = CL_Char_toNat (CL_Char_ofNat n)’ by asm_simp_tac std_ss [] >>
      pop_assum mp_tac >> simp_tac std_ss [CL_Char_toNat_ofNat])
  >- (simp_tac std_ss [CL_Char_ofNat_def] >> rw [] >> gvs [])
QED

(* computation rules in the form EVAL can use (the `else` branch is never reached on valid code points) *)
Theorem CL_Char_ofNatAux_eq_compute:
  !m n. CL_Char_ofNatAux m = CL_Char_ofNatAux n <=>
        if (m < 55296 \/ 57343 < m /\ m < 1114112) /\ (n < 55296 \/ 57343 < n /\ n < 1114112) then m = n
        else CL_Char_ofNatAux m = CL_Char_ofNatAux n
Proof
  rpt gen_tac >> IF_CASES_TAC >> simp_tac std_ss [] >>
  pop_assum (fn th => assume_tac (CONJUNCT1 th) >> assume_tac (CONJUNCT2 th)) >>
  eq_tac >> simp [] >> disch_tac >>
  ‘CL_Char_toNat (CL_Char_ofNatAux m) = m /\ CL_Char_toNat (CL_Char_ofNatAux n) = n’
    by (conj_tac >> irule CL_Char_toNat_ofNatAux >> asm_simp_tac std_ss []) >>
  metis_tac []
QED

Theorem CL_Char_toNat_ofNatAux_compute:
  !n. CL_Char_toNat (CL_Char_ofNatAux n) =
      if n < 55296 \/ 57343 < n /\ n < 1114112 then n else CL_Char_toNat (CL_Char_ofNatAux n)
Proof
  rw [] >> irule CL_Char_toNat_ofNatAux >> simp []
QED
