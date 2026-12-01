Theory CL3_SetModel_TupleTower_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Univ
  CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.Tower.teleNth  SetModel_TupleTower.lean:127 *)
Definition CL_SetTheory_Tower_teleNth_def:
  (CL_SetTheory_Tower_teleNth : 'V CL_SetTheory_ops -> num -> 'V CL_SetTheory_Tower_TeleS -> num -> 'V list -> 'V)
    (L:'V CL_SetTheory_ops)
    0
    CL_SetTheory_Tower_TeleS_nil
    _
    _ =
    CL_SetTheory_empty L /\
  (CL_SetTheory_Tower_teleNth : 'V CL_SetTheory_ops -> num -> 'V CL_SetTheory_Tower_TeleS -> num -> 'V list -> 'V)
    (L:'V CL_SetTheory_ops)
    (SUC _)
    (CL_SetTheory_Tower_TeleS_cons A _)
    0
    _ =
    A /\
  (CL_SetTheory_Tower_teleNth : 'V CL_SetTheory_ops -> num -> 'V CL_SetTheory_Tower_TeleS -> num -> 'V list -> 'V)
    (L:'V CL_SetTheory_ops)
    (SUC (n:num))
    (CL_SetTheory_Tower_TeleS_cons _ B)
    (SUC (i:num))
    ((a:'V) :: (ass:'V list)) =
    CL_SetTheory_Tower_teleNth L n (B a) i ass /\
  (CL_SetTheory_Tower_teleNth : 'V CL_SetTheory_ops -> num -> 'V CL_SetTheory_Tower_TeleS -> num -> 'V list -> 'V)
    (L:'V CL_SetTheory_ops)
    (SUC _)
    (CL_SetTheory_Tower_TeleS_cons _ _)
    (SUC _)
    [] =
    CL_SetTheory_empty L
End

(* Lean: ConLeche.SetTheory.Tower.PropS  SetModel_TupleTower.lean:135 *)
Definition CL_SetTheory_Tower_PropS_def:
  ((CL_SetTheory_Tower_PropS : 'V CL_SetTheory_ops -> num -> 'V CL_SetTheory_Tower_TeleS -> bool)
     (L:'V CL_SetTheory_ops)
     0
     CL_SetTheory_Tower_TeleS_nil <=>
     T) /\
  ((CL_SetTheory_Tower_PropS : 'V CL_SetTheory_ops -> num -> 'V CL_SetTheory_Tower_TeleS -> bool)
     (L:'V CL_SetTheory_ops)
     (SUC (n:num))
     (CL_SetTheory_Tower_TeleS_cons A B) <=>
     L.Mem A (CL_SetTheory_univZero L) /\ (!(a:'V). L.Mem a A ==> CL_SetTheory_Tower_PropS L n (B a)))
End

(* Lean: ConLeche.SetTheory.Tower.BoundS  SetModel_TupleTower.lean:141 *)
Definition CL_SetTheory_Tower_BoundS_def:
  ((CL_SetTheory_Tower_BoundS : 'V CL_SetTheory_ops -> num -> num -> 'V CL_SetTheory_Tower_TeleS -> bool)
     (L:'V CL_SetTheory_ops)
     (w:num)
     0
     CL_SetTheory_Tower_TeleS_nil <=>
     T) /\
  ((CL_SetTheory_Tower_BoundS : 'V CL_SetTheory_ops -> num -> num -> 'V CL_SetTheory_Tower_TeleS -> bool)
     (L:'V CL_SetTheory_ops)
     (w:num)
     (SUC (n:num))
     (CL_SetTheory_Tower_TeleS_cons A B) <=>
     L.Mem A (CL_SetTheory_univ L w) /\ (!(a:'V). L.Mem a A ==> CL_SetTheory_Tower_BoundS L w n (B a)))
End

(* Lean: ConLeche.SetTheory.Tower.FitsS.length_eq  SetModel_TupleTower.lean:149 *)
Theorem CL_SetTheory_Tower_FitsS_length_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (TT:'V CL_SetTheory_Tower_TeleS).
       CL_TeleS_ok n TT ==> (!(ass:'V list). CL_SetTheory_Tower_FitsS L n TT ass ==> LENGTH ass = n))
Proof
  gen_tac >> disch_tac >> ho_match_mp_tac CL_TeleS_ok_ind >>
  conj_tac
  >- (Cases >> simp [CL_SetTheory_Tower_FitsS_def]) >>
  rpt gen_tac >> disch_tac >> Cases_on `ass` >>
  simp [CL_SetTheory_Tower_FitsS_def] >> metis_tac []
QED
