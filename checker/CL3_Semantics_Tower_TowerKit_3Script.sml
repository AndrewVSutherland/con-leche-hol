Theory CL3_Semantics_Tower_TowerKit_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Core CLT_SetTheory_Derive_Univ CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.SpineFit  Semantics_Tower_TowerKit.lean:103 *)
Definition CL_Semantics_SpineFit_def:
  ((CL_Semantics_SpineFit : 'V CL_SetTheory_ops -> (num -> 'V) -> CL_Term_Term list -> 'V list -> bool)
     (L:'V CL_SetTheory_ops)
     (rho:num -> 'V)
     []
     [] <=>
     T) /\
  ((CL_Semantics_SpineFit : 'V CL_SetTheory_ops -> (num -> 'V) -> CL_Term_Term list -> 'V list -> bool)
     (L:'V CL_SetTheory_ops)
     (rho:num -> 'V)
     ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list))
     ((a:'V) :: (ass:'V list)) <=>
     L.Mem a (CL_Semantics_interp L rho FF) /\ CL_Semantics_SpineFit L (CL_Semantics_cons a rho) Fs ass) /\
  ((CL_Semantics_SpineFit : 'V CL_SetTheory_ops -> (num -> 'V) -> CL_Term_Term list -> 'V list -> bool)
     (L:'V CL_SetTheory_ops)
     (rho:num -> 'V)
     _
     _ <=>
     F)
End

(* Lean: ConLeche.Semantics.FieldsBound  Semantics_Tower_TowerKit.lean:111 *)
Definition CL_Semantics_FieldsBound_def:
  ((CL_Semantics_FieldsBound : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (w:num)
     (rho:num -> 'V)
     [] <=>
     T) /\
  ((CL_Semantics_FieldsBound : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (w:num)
     (rho:num -> 'V)
     ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list)) <=>
     L.Mem (CL_Semantics_interp L rho FF) (CL_SetTheory_univ L w) /\
     (!(a:'V).
        L.Mem a (CL_Semantics_interp L rho FF) ==> CL_Semantics_FieldsBound L w (CL_Semantics_cons a rho) Fs))
End

(* Lean: ConLeche.Semantics.consList_append  Semantics_Tower_TowerKit.lean:119 *)
Theorem CL_Semantics_consList_append:
  !(xs:'V list) (ys:'V list) (rho:num -> 'V).
    CL_Semantics_consList (xs ++ ys) rho = CL_Semantics_consList ys (CL_Semantics_consList xs rho)
Proof
  Induct_on `xs` >> simp [CL_Semantics_consList_def]
QED

(* Lean: ConLeche.Semantics.SpineFit.append  Semantics_Tower_TowerKit.lean:125 *)
Theorem CL_Semantics_SpineFit_append:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs1:CL_Term_Term list) (as1:'V list) (Fs2:CL_Term_Term list) (as2:'V list) (rho:num -> 'V).
       CL_Semantics_SpineFit L rho Fs1 as1 ==>
       CL_Semantics_SpineFit L (CL_Semantics_consList as1 rho) Fs2 as2 ==>
       CL_Semantics_SpineFit L rho (Fs1 ++ Fs2) (as1 ++ as2))
Proof
  gen_tac >> disch_tac >> Induct_on `Fs1` >>
  Cases_on `as1` >> simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.spineFit_append_inv  Semantics_Tower_TowerKit.lean:138 *)
Theorem CL_Semantics_spineFit_append_inv:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Ds1:CL_Term_Term list) (Ds2:CL_Term_Term list) (rho:num -> 'V) (ass:'V list).
       CL_Semantics_SpineFit L rho (Ds1 ++ Ds2) ass ==>
       (?(as1:'V list) (as2:'V list).
          ass = as1 ++ as2 /\
          CL_Semantics_SpineFit L rho Ds1 as1 /\
          CL_Semantics_SpineFit L (CL_Semantics_consList as1 rho) Ds2 as2))
Proof
  gen_tac >> disch_tac >> Induct_on `Ds1`
  >- (rw [] >> qexistsl_tac [`[]`, `ass`] >>
      simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def])
  >> rpt gen_tac >> Cases_on `ass` >> simp [CL_Semantics_SpineFit_def]
  >> strip_tac
  >> first_x_assum (qspecl_then [`Ds2`, `CL_Semantics_cons h' rho`, `t`] mp_tac)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> disch_then (qx_choosel_then [`xs`, `ys`] strip_assume_tac)
  >> qexistsl_tac [`h'::xs`, `ys`]
  >> simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def]
QED

(* Lean: ConLeche.Semantics.SpineFit.length_eq  Semantics_Tower_TowerKit.lean:149 *)
Theorem CL_Semantics_SpineFit_length_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (rho:num -> 'V) (ass:'V list).
       CL_Semantics_SpineFit L rho Fs ass ==> LENGTH ass = LENGTH Fs)
Proof
  gen_tac >> disch_tac >> Induct_on `Fs` >>
  Cases_on `ass` >> simp [CL_Semantics_SpineFit_def] >>
  metis_tac []
QED
