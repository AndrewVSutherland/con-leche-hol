Theory CL3_SetTheory_Basic_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Core CLT_SetTheory_Derive_Pt CL_SetTheory_Derive_Univ_1
  CLT_SetTheory_Derive_Omega CLT_SetTheory_Basic CLT_SetTheory_Derive_Natrec CLT_SetTheory_Derive_Graphs
  CL3_SetTheory_Derive_Pt_1 CL3_SetTheory_Derive_Omega_1 CL3_SetTheory_Derive_Omega_2
  CL3_SetTheory_Derive_Natrec_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.eqv_mem_univ  SetTheory_Basic.lean:56 *)
Theorem CL_SetTheory_eqv_mem_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(x:'V) (y:'V). L.Mem (CL_SetTheory_eqv L x y) (CL_SetTheory_univ L 0))
Proof
  simp [CL_SetTheory_univ_zero, CL_SetTheory_eqv_mem_univZero]
QED

(* Lean: ConLeche.SetTheory.natzero_mem  SetTheory_Basic.lean:67 *)
Theorem CL_SetTheory_natzero_mem:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> L.Mem (CL_SetTheory_natzero L) (CL_SetTheory_omega L)
Proof
  simp [CL_SetTheory_natzero_def, CL_SetTheory_empty_mem_omega]
QED

(* Lean: ConLeche.SetTheory.natsucc_mem  SetTheory_Basic.lean:69 *)
Theorem CL_SetTheory_natsucc_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:'V). L.Mem n (CL_SetTheory_omega L) ==> L.Mem (CL_SetTheory_natsucc L n) (CL_SetTheory_omega L))
Proof
  simp [CL_SetTheory_natsucc_def, CL_SetTheory_vsucc_mem_omega]
QED

(* Lean: ConLeche.SetTheory.natrec_zero  SetTheory_Basic.lean:72 *)
Theorem CL_SetTheory_natrec_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(z:'V) (s:'V). CL_SetTheory_natrec L z s (CL_SetTheory_natzero L) = z)
Proof
  simp [CL_SetTheory_natzero_def, CL_SetTheory_natrec_empty]
QED

(* Lean: ConLeche.SetTheory.natrec_succ  SetTheory_Basic.lean:75 *)
Theorem CL_SetTheory_natrec_succ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(z:'V) (s:'V) (n:'V).
       L.Mem n (CL_SetTheory_omega L) ==>
       CL_SetTheory_natrec L z s (CL_SetTheory_natsucc L n) =
         CL_SetTheory_app L (CL_SetTheory_app L s n) (CL_SetTheory_natrec L z s n))
Proof
  simp [CL_SetTheory_natsucc_def, CL_SetTheory_natrec_vsucc]
QED

(* Lean: ConLeche.SetTheory.natrec_mem  SetTheory_Basic.lean:79 *)
Theorem CL_SetTheory_natrec_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(M:'V) (z:'V) (s:'V) (n:'V).
       L.Mem z (CL_SetTheory_app L M (CL_SetTheory_natzero L)) ==>
       (!(k:'V).
          L.Mem k (CL_SetTheory_omega L) ==>
          (!(ih:'V).
             L.Mem ih (CL_SetTheory_app L M k) ==>
             L.Mem (CL_SetTheory_app L (CL_SetTheory_app L s k) ih)
               (CL_SetTheory_app L M (CL_SetTheory_natsucc L k)))) ==>
       L.Mem n (CL_SetTheory_omega L) ==>
       L.Mem (CL_SetTheory_natrec L z s n) (CL_SetTheory_app L M n))
Proof
  REWRITE_TAC [CL_SetTheory_natzero_def, CL_SetTheory_natsucc_def] >>
  ACCEPT_TAC CL_SetTheory_natrec_mem_vsucc
QED

(* Lean: ConLeche.SetTheory.prop_ext  SetTheory_Basic.lean:89 *)
Theorem CL_SetTheory_prop_ext:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (B:'V).
       L.Mem A (CL_SetTheory_univ L 0) ==>
       L.Mem B (CL_SetTheory_univ L 0) ==>
       (L.Mem (CL_SetTheory_pt L) A ==> L.Mem (CL_SetTheory_pt L) B) ==>
       (L.Mem (CL_SetTheory_pt L) B ==> L.Mem (CL_SetTheory_pt L) A) ==>
       A = B)
Proof
  rpt gen_tac >> disch_tac >>
  simp [CL_SetTheory_univ_zero] >>
  metis_tac [CL_SetTheory_univZero_ext]
QED
