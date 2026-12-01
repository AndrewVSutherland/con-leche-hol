Theory CL3_SetTheory_Derive_Pt_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Core CL_SetTheory_Derive_Pt_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.univZero_ext  SetTheory_Derive_Pt.lean:129 *)
Theorem CL_SetTheory_univZero_ext:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (B:'V).
       L.Mem A (CL_SetTheory_univZero L) ==>
       L.Mem B (CL_SetTheory_univZero L) ==>
       (L.Mem (CL_SetTheory_pt L) A ==> L.Mem (CL_SetTheory_pt L) B) ==>
       (L.Mem (CL_SetTheory_pt L) B ==> L.Mem (CL_SetTheory_pt L) A) ==>
       A = B)
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_SetTheory L` (fn h =>
    assume_tac h >>
    irule (CONJUNCT1 (REWRITE_RULE [CL_SetTheory_def] h))) >>
  metis_tac [CL_SetTheory_eq_pt_of_mem_univZero]
QED

(* Lean: ConLeche.SetTheory.eqv_mem_univZero  SetTheory_Derive_Pt.lean:186 *)
Theorem CL_SetTheory_eqv_mem_univZero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(x:'V) (y:'V). L.Mem (CL_SetTheory_eqv L x y) (CL_SetTheory_univZero L))
Proof
  simp [CL_SetTheory_eqv_def, CL_SetTheory_truthVal_mem_univZero]
QED

(* Lean: ConLeche.SetTheory.eq_of_mem_eqv  SetTheory_Derive_Pt.lean:189 *)
Theorem CL_SetTheory_eq_of_mem_eqv:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(a:'V) (x:'V) (y:'V). L.Mem a (CL_SetTheory_eqv L x y) ==> x = y)
Proof
  simp [CL_SetTheory_eqv_def, CL_SetTheory_mem_truthVal]
QED

(* Lean: ConLeche.SetTheory.pt_mem_eqv_self  SetTheory_Derive_Pt.lean:192 *)
Theorem CL_SetTheory_pt_mem_eqv_self:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> (!(x:'V). L.Mem (CL_SetTheory_pt L) (CL_SetTheory_eqv L x x))
Proof
  simp [CL_SetTheory_eqv_def, CL_SetTheory_mem_truthVal]
QED
