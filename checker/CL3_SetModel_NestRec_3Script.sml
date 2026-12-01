Theory CL3_SetModel_NestRec_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Core CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Omega CL_SetTheory_Derive_Pair_1
  CLT_SetTheory_Derive_Graphs CL3_SetModel_UnionRec_1 CL3_SetTheory_Derive_Omega_1 CL3_SetTheory_Derive_Omega_2
  CL3_SetModel_NestRec_1 CL3_SetModel_NestRec_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.NDec  SetModel_NestRec.lean:153 *)
Datatype:
  CL_SetTheory_NDec = <|
    cls : num ;
    c : num ;
    t : 'V ;
    j : num ;
    fs : 'V list
  |>
End

(* Lean: ConLeche.SetTheory.nenc  SetModel_NestRec.lean:162 *)
Definition CL_SetTheory_nenc_def:
  (CL_SetTheory_nenc : 'V CL_SetTheory_ops -> num -> num -> 'V -> 'V -> 'V) (L:'V CL_SetTheory_ops) (b:num)
    (c:num)
    (t:'V)
    (x:'V) =
    CL_SetTheory_kpair L (CL_SetTheory_vnat L b) (CL_SetTheory_tagged L c t x)
End

(* Lean: ConLeche.SetTheory.nenc_inj  SetModel_NestRec.lean:165 *)
Theorem CL_SetTheory_nenc_inj:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(b:num) (c:num) (b':num) (c':num) (t:'V) (x:'V) (t':'V) (x':'V).
       CL_SetTheory_nenc L b c t x = CL_SetTheory_nenc L b' c' t' x' ==>
       b = b' /\ c = c' /\ t = t' /\ x = x')
Proof
  rw [CL_SetTheory_nenc_def] >>
  drule_all_then strip_assume_tac CL_SetTheory_kpair_inj >>
  metis_tac [CL_SetTheory_vnat_inj, CL_SetTheory_tagged_inj]
QED

(* Lean: ConLeche.SetTheory.addOwn  SetModel_NestRec.lean:172 *)
Definition CL_SetTheory_addOwn_def:
  (CL_SetTheory_addOwn : 'V CL_SetTheory_ops -> (num -> num -> 'V -> 'V -> bool) -> num -> num -> (num -> 'V) -> (num -> 'V) -> num -> num -> 'V -> 'V -> bool)
    (L:'V CL_SetTheory_ops)
    (G:num -> num -> 'V -> 'V -> bool)
    (b:num)
    (N:num)
    (Is:num -> 'V)
    (Y:num -> 'V)
    (b':num)
    (c:num)
    (t:'V)
    (y:'V) <=>
    G b' c t y \/ b' = b /\ c < N /\ L.Mem t (Is c) /\ L.Mem y (CL_SetTheory_app L (Y c) t)
End
