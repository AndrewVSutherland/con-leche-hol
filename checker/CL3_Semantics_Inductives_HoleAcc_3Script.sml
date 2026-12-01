Theory CL3_Semantics_Inductives_HoleAcc_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_SetTheory_Core CLT_SetModel_Ops CL_Semantics_Interp_1
  CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Empty
  CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2
  CL3_Semantics_Interp_1 CL3_Semantics_NoBVar_1 CL3_Semantics_Inductives_HoleAcc_1
  CL3_Semantics_Inductives_HoleAcc_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.ConstOn.ptOn  Semantics_Inductives_HoleAcc.lean:337 *)
Theorem CL_Semantics_ConstOn_ptOn:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:(num -> 'V) -> (num -> 'V) -> bool) (a:CL_Term_Term).
       CL_Semantics_ConstOn L R a ==> CL_Semantics_PtOn L R a)
Proof
  rw [CL_Semantics_ConstOn_def, CL_Semantics_PtOn_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.PtOn.of_eqOn  Semantics_Inductives_HoleAcc.lean:340 *)
Theorem CL_Semantics_PtOn_of_eqOn:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:(num -> 'V) -> (num -> 'V) -> bool) (P:(num -> 'V) -> bool).
       (!(rho:num -> 'V) (rho':num -> 'V). R rho rho' ==> P rho /\ P rho') ==>
       (!(a:CL_Term_Term) (b:CL_Term_Term).
          (!(rho:num -> 'V). P rho ==> CL_Semantics_interp L rho a = CL_Semantics_interp L rho b) ==>
          CL_Semantics_PtOn L R b ==>
          CL_Semantics_PtOn L R a))
Proof
  rw [CL_Semantics_PtOn_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.PtOn.pi  Semantics_Inductives_HoleAcc.lean:348 *)
Theorem CL_Semantics_PtOn_pi:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:(num -> 'V) -> (num -> 'V) -> bool) (D:CL_Term_Term) (B:CL_Term_Term).
       CL_Semantics_ConstOn L R D ==>
       CL_Semantics_FibTyOn L R D B ==>
       CL_Semantics_PtOn L (CL_Semantics_FrameRel_underBoth L R D) B ==>
       CL_Semantics_PtOn L R (CL_Term_Term_pi D B))
Proof
  rw [CL_Semantics_ConstOn_def, CL_Semantics_FibTyOn_def,
      CL_Semantics_PtOn_def, CL_Semantics_interp_pi] >>
  qpat_x_assum `!r r'. R r r' ==> _ /\ _`
    (qspecl_then [`rho`, `rho'`] mp_tac) >>
  simp [] >> strip_tac >>
  simp [CL_SetModel_pt_mem_piV_iff] >> rpt strip_tac >>
  `L.Mem x (CL_Semantics_interp L rho D)` by
    (qpat_x_assum `!r r'. R r r' ==> CL_Semantics_interp L r D = _`
       (qspecl_then [`rho`, `rho'`] mp_tac) >>
     simp [] >> disch_then SUBST1_TAC >> simp []) >>
  `CL_Semantics_FrameRel_underBoth L R D
      (CL_Semantics_cons x rho) (CL_Semantics_cons x rho')` by
    (rw [CL_Semantics_FrameRel_underBoth_def] >>
     qexistsl_tac [`x`, `rho`, `rho'`] >> simp []) >>
  qpat_x_assum `!r r'. CL_Semantics_FrameRel_underBoth L R D r r' ==> _`
    (qspecl_then [`CL_Semantics_cons x rho`, `CL_Semantics_cons x rho'`] mp_tac) >>
  simp [] >> disch_then irule >>
  qpat_x_assum `L.Mem _ (CL_SetModel_piV _ _ _)` mp_tac >>
  simp [CL_SetModel_pt_mem_piV_iff] >>
  disch_then (qspec_then `x` mp_tac) >> simp []
QED

(* Lean: ConLeche.Semantics.PtOn.holeApp  Semantics_Inductives_HoleAcc.lean:360 *)
Theorem CL_Semantics_PtOn_holeApp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Q:num -> num -> bool) (R:(num -> 'V) -> (num -> 'V) -> bool).
       CL_Semantics_PtFreeOn L Q R ==>
       (!(h:num) (es:CL_Term_Term list).
          Q h (LENGTH es) ==> CL_Semantics_PtOn L R (CL_Term_Term_mkAppN (CL_Term_Term_bvar h) es)))
Proof
  rw [CL_Semantics_PtOn_def, CL_Semantics_interp_mkAppN_foldl,
      CL_Semantics_interp_bvar, CL_Semantics_PtFreeOn_def] >>
  qpat_x_assum `!r r'. R r r' ==> _`
    (qspecl_then [`rho`, `rho'`] mp_tac) >>
  simp [] >>
  disch_then (qspecl_then [`h`, `MAP (CL_Semantics_interp L rho) es`] mp_tac) >>
  simp []
QED

(* Lean: ConLeche.Semantics.liftM  Semantics_Inductives_HoleAcc.lean:370 *)
Definition CL_Semantics_liftM_def:
  ((CL_Semantics_liftM : (num -> bool) -> num -> bool) (M:num -> bool) 0 <=> T) /\
  ((CL_Semantics_liftM : (num -> bool) -> num -> bool) (M:num -> bool) (SUC (i:num)) <=> M i)
End

(* Lean: ConLeche.Semantics.InvOn.const  Semantics_Inductives_HoleAcc.lean:376 *)
Theorem CL_Semantics_InvOn_const:
  !(M:num -> bool) (c:'V). CL_Semantics_InvOn M (\(x:num -> 'V). c)
Proof
  simp [CL_Semantics_InvOn_def]
QED

(* Lean: ConLeche.Semantics.InvOn.pi  Semantics_Inductives_HoleAcc.lean:379 *)
Theorem CL_Semantics_InvOn_pi:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (M:num -> bool) (D:CL_Term_Term).
       CL_Semantics_NoBVar (\(i:num). ~M i) D ==>
       (!(Bb:(num -> 'V) -> 'V).
          CL_Semantics_InvOn (CL_Semantics_liftM M) Bb ==>
          CL_Semantics_InvOn M (CL_Semantics_piBound L w D Bb)))
Proof
  rw [CL_Semantics_InvOn_def] >>
  `CL_Semantics_interp L rho D = CL_Semantics_interp L rho' D` by
    (qpat_x_assum `CL_SetTheory L` (fn th =>
       qspecl_then [`D`, `\i. ~M i`, `rho`, `rho'`] mp_tac
         (MATCH_MP CL_Semantics_interp_congr_noBVar th)) >>
     simp [CL_Semantics_AgreeOff_def]) >>
  `!d. Bb (CL_Semantics_cons d rho) = Bb (CL_Semantics_cons d rho')` by
    (gen_tac >>
     qpat_x_assum `!r r'. (!i. CL_Semantics_liftM M i ==> _) ==> _`
       (qspecl_then [`CL_Semantics_cons d rho`, `CL_Semantics_cons d rho'`] irule) >>
     gen_tac >> Cases_on `i` >> simp [CL_Semantics_liftM_def, CL_Semantics_cons_def]) >>
  simp [CL_Semantics_piBound_def]
QED
