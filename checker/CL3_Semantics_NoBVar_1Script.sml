Theory CL3_Semantics_NoBVar_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Semantics_Interp CLT_SetTheory_Core CLT_Term_Syntax
  CLT_Verify_Denote_VClosed CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple
  CLT_SetTheory_Derive_Graphs CLT_SetModel_Ops CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Pt
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.shiftP  Semantics_NoBVar.lean:33 *)
Definition CL_Semantics_shiftP_def:
  ((CL_Semantics_shiftP : (num -> bool) -> num -> bool) (P:num -> bool) 0 <=> F) /\
  ((CL_Semantics_shiftP : (num -> bool) -> num -> bool) (P:num -> bool) (SUC (i:num)) <=> P i)
End
(* Lean: ConLeche.Semantics.NoBVar  Semantics_NoBVar.lean:38 *)
Definition CL_Semantics_NoBVar_def:
  ((CL_Semantics_NoBVar : (num -> bool) -> CL_Term_Term -> bool) (P:num -> bool) (CL_Term_Term_bvar i) <=>
     ~P i) /\
  ((CL_Semantics_NoBVar : (num -> bool) -> CL_Term_Term -> bool) (P:num -> bool) (CL_Term_Term_sort _) <=>
     T) /\
  ((CL_Semantics_NoBVar : (num -> bool) -> CL_Term_Term -> bool) (P:num -> bool) (CL_Term_Term_const _ _) <=>
     T) /\
  ((CL_Semantics_NoBVar : (num -> bool) -> CL_Term_Term -> bool) (P:num -> bool) CL_Term_Term_prf <=> T) /\
  ((CL_Semantics_NoBVar : (num -> bool) -> CL_Term_Term -> bool) (P:num -> bool) (CL_Term_Term_app f a) <=>
     CL_Semantics_NoBVar P f /\ CL_Semantics_NoBVar P a) /\
  ((CL_Semantics_NoBVar : (num -> bool) -> CL_Term_Term -> bool) (P:num -> bool) (CL_Term_Term_lam A b) <=>
     CL_Semantics_NoBVar P A /\ CL_Semantics_NoBVar (CL_Semantics_shiftP P) b) /\
  ((CL_Semantics_NoBVar : (num -> bool) -> CL_Term_Term -> bool) (P:num -> bool) (CL_Term_Term_pi A B) <=>
     CL_Semantics_NoBVar P A /\ CL_Semantics_NoBVar (CL_Semantics_shiftP P) B) /\
  ((CL_Semantics_NoBVar : (num -> bool) -> CL_Term_Term -> bool) (P:num -> bool) (CL_Term_Term_letE v b) <=>
     CL_Semantics_NoBVar P v /\ CL_Semantics_NoBVar (CL_Semantics_shiftP P) b) /\
  ((CL_Semantics_NoBVar : (num -> bool) -> CL_Term_Term -> bool) (P:num -> bool) (CL_Term_Term_eqE a b) <=>
     CL_Semantics_NoBVar P a /\ CL_Semantics_NoBVar P b) /\
  ((CL_Semantics_NoBVar : (num -> bool) -> CL_Term_Term -> bool) (P:num -> bool) (CL_Term_Term_fst e) <=>
     CL_Semantics_NoBVar P e) /\
  ((CL_Semantics_NoBVar : (num -> bool) -> CL_Term_Term -> bool) (P:num -> bool) (CL_Term_Term_snd e) <=>
     CL_Semantics_NoBVar P e)
End
(* Lean: ConLeche.Semantics.AgreeOff  Semantics_NoBVar.lean:52 *)
Definition CL_Semantics_AgreeOff_def:
  (CL_Semantics_AgreeOff : (num -> bool) -> (num -> 'V) -> (num -> 'V) -> bool) (P:num -> bool)
    (sigma:num -> 'V)
    (sigma':num -> 'V) <=>
    !(i:num). ~P i ==> sigma i = sigma' i
End
(* Lean: ConLeche.Semantics.agreeOff_cons  Semantics_NoBVar.lean:56 *)
Theorem CL_Semantics_agreeOff_cons:
  !(P:num -> bool) (sigma:num -> 'V) (sigma':num -> 'V).
    CL_Semantics_AgreeOff P sigma sigma' ==>
    (!(x:'V).
       CL_Semantics_AgreeOff (CL_Semantics_shiftP P) (CL_Semantics_cons x sigma)
         (CL_Semantics_cons x sigma'))
Proof
  rw [CL_Semantics_AgreeOff_def] >>
  Cases_on `i` >> fs [CL_Semantics_shiftP_def, CL_Semantics_cons_def]
QED
(* Lean: ConLeche.Semantics.interp_congr_noBVar  Semantics_NoBVar.lean:63 *)
Theorem CL_Semantics_interp_congr_noBVar:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(e:CL_Term_Term) (P:num -> bool) (sigma:num -> 'V) (sigma':num -> 'V).
       CL_Semantics_NoBVar P e ==>
       CL_Semantics_AgreeOff P sigma sigma' ==>
       CL_Semantics_interp L sigma e = CL_Semantics_interp L sigma' e)
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_Semantics_NoBVar_def, CL_Semantics_interp_def] >> rpt strip_tac
  >~ [`CL_SetModel_lamV _ _ _ = _`]
  >- (MK_COMB_TAC >- metis_tac [] >>
      rw [FUN_EQ_THM] >> metis_tac [CL_Semantics_agreeOff_cons])
  >~ [`CL_SetModel_piV _ _ _ = _`]
  >- (MK_COMB_TAC >- metis_tac [] >>
      rw [FUN_EQ_THM] >> metis_tac [CL_Semantics_agreeOff_cons])
  >> metis_tac [CL_Semantics_AgreeOff_def, CL_Semantics_agreeOff_cons]
QED
(* Lean: ConLeche.Semantics.shiftP_mono  Semantics_NoBVar.lean:105 *)
Theorem CL_Semantics_shiftP_mono:
  !(P:num -> bool) (Q:num -> bool).
    (!(i:num). Q i ==> P i) ==> (!(i:num). CL_Semantics_shiftP Q i ==> CL_Semantics_shiftP P i)
Proof
  rpt strip_tac >> Cases_on `i` >> fs [CL_Semantics_shiftP_def]
QED
(* Lean: ConLeche.Semantics.NoBVar.mono  Semantics_NoBVar.lean:110 *)
Theorem CL_Semantics_NoBVar_mono:
  !(e:CL_Term_Term) (P:num -> bool) (Q:num -> bool).
    (!(i:num). Q i ==> P i) ==> CL_Semantics_NoBVar P e ==> CL_Semantics_NoBVar Q e
Proof
  Induct >> simp [CL_Semantics_NoBVar_def] >> rpt strip_tac >>
  metis_tac [CL_Semantics_shiftP_mono]
QED

Theorem CL_Semantics_shiftP_above[local]:
  !k P. (!i. P i ==> k <= i) ==>
    !i. CL_Semantics_shiftP P i ==> SUC k <= i
Proof
  rpt strip_tac >> Cases_on `i` >> fs [CL_Semantics_shiftP_def]
QED
(* Lean: ConLeche.Semantics.NoBVar_of_bvarsBelow  Semantics_NoBVar.lean:127 *)
Theorem CL_Semantics_NoBVar_of_bvarsBelow:
  !(e:CL_Term_Term) (k:num) (P:num -> bool).
    CL_Term_Term_bvarsBelow k e ==> (!(i:num). P i ==> k <= i) ==> CL_Semantics_NoBVar P e
Proof
  Induct >> simp [CL_Semantics_NoBVar_def, CL_Term_Term_bvarsBelow_def, GSYM ADD1] >>
  rpt strip_tac >> metis_tac [CL_Semantics_shiftP_above, NOT_LESS_EQUAL]
QED
