Theory CL3_Semantics_Inductives_HoleAcc_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core CLT_SetTheory_Derive_Tg CLT_Term_Syntax CLT_Semantics_Interp
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_TypeU CL_SetTheory_Core_1 CLT_SetTheory_Derive_Empty
  CL_SetTheory_Derive_Empty_1 CL_SetTheory_Derive_Pair_1 CL_SetTheory_Derive_Graphs_1
  CL_SetTheory_Derive_Universe_1 CL_SetTheory_Derive_Graphs_2 CLT_SetTheory_Derive_Pair
  CL_SetTheory_Derive_Tg_1 CL_SetTheory_Derive_Pt_1 CL_SetModel_Ops_3 CLT_SetModel_Ops
  CLT_SetTheory_Derive_Sigma CL_Semantics_Interp_1 CL3_Semantics_Inductives_HoleMono_1
  CL3_Semantics_Inductives_HoleMono_2 CL3_Semantics_NoBVar_1 CL3_SetTheory_Derive_Tg_1 CL3_SetModel_Ops_1
  CL3_SetModel_Ops_2 CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2 CL3_Semantics_Interp_1
  CL3_Semantics_Inductives_HoleAcc_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.Holds  Semantics_Inductives_HoleAcc.lean:80 *)
Definition CL_Semantics_Holds_def:
  (CL_Semantics_Holds : 'V CL_SetTheory_ops -> (num -> 'V) -> num # ('V list # 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (rho:num -> 'V)
    (oo:num # ('V list # 'V)) <=>
    L.Mem (SND (SND oo)) (FOLDL (CL_SetTheory_app L) (rho (FST oo)) (FST (SND oo)))
End

(* Lean: ConLeche.Semantics.Adm  Semantics_Inductives_HoleAcc.lean:84 *)
Definition CL_Semantics_Adm_def:
  (CL_Semantics_Adm : (num -> num -> bool) -> num # ('V list # 'V) -> bool) (Q:num -> num -> bool)
    (oo:num # ('V list # 'V)) <=>
    Q (FST oo) (LENGTH (FST (SND oo)))
End

(* Lean: ConLeche.Semantics.SmallAt  Semantics_Inductives_HoleAcc.lean:87 *)
Definition CL_Semantics_SmallAt_def:
  (CL_Semantics_SmallAt : 'V CL_SetTheory_ops -> num -> 'V -> bool) (L:'V CL_SetTheory_ops) (w:num) (x:'V) <=>
    w <> 0 ==> L.Mem x (CL_SetTheory_tg L w)
End

(* Lean: ConLeche.Semantics.SmallAt.zero  Semantics_Inductives_HoleAcc.lean:92 *)
Theorem CL_Semantics_SmallAt_zero:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> (!(x:'V). CL_Semantics_SmallAt L 0 x)
Proof
  simp [CL_Semantics_SmallAt_def]
QED

(* Lean: ConLeche.Semantics.AccOn  Semantics_Inductives_HoleAcc.lean:94 *)
Definition CL_Semantics_AccOn_def:
  (CL_Semantics_AccOn : 'V CL_SetTheory_ops -> num -> (num -> num -> bool) -> ((num -> 'V) -> (num -> 'V) -> bool) -> ((num -> 'V) -> 'V) -> CL_Term_Term -> bool)
    (L:'V CL_SetTheory_ops)
    (w:num)
    (Q:num -> num -> bool)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    (A:(num -> 'V) -> 'V)
    (a:CL_Term_Term) <=>
    !(rho:num -> 'V) (rho0:num -> 'V).
      R rho rho0 ==>
      (!(x:'V).
         CL_Semantics_SmallAt L w x ==>
         L.Mem x (CL_Semantics_interp L rho a) ==>
         (?(B:'V) (g:'V -> num # ('V list # 'V)).
            CL_SetTheory_Subset L B (A rho) /\
            (!(b:'V). L.Mem b B ==> CL_Semantics_Adm Q (g b) /\ CL_Semantics_Holds L rho (g b)) /\
            (!(rho':num -> 'V).
               R rho rho' ==>
               (!(b:'V). L.Mem b B ==> CL_Semantics_Holds L rho' (g b)) ==>
               L.Mem x (CL_Semantics_interp L rho' a))))
End

(* Lean: ConLeche.Semantics.SizeOn  Semantics_Inductives_HoleAcc.lean:102 *)
Definition CL_Semantics_SizeOn_def:
  (CL_Semantics_SizeOn : 'V CL_SetTheory_ops -> num -> ((num -> 'V) -> (num -> 'V) -> bool) -> ((num -> 'V) -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (w:num)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    (A:(num -> 'V) -> 'V) <=>
    !(rho:num -> 'V) (rho0:num -> 'V). R rho rho0 ==> CL_Semantics_SmallAt L w (A rho)
End

(* Lean: ConLeche.Semantics.InvOn  Semantics_Inductives_HoleAcc.lean:106 *)
Definition CL_Semantics_InvOn_def:
  (CL_Semantics_InvOn : (num -> bool) -> ((num -> 'V) -> 'V) -> bool) (M:num -> bool) (A:(num -> 'V) -> 'V) <=>
    !(rho:num -> 'V) (rho':num -> 'V). (!(i:num). M i ==> rho i = rho' i) ==> A rho = A rho'
End

(* Lean: ConLeche.Semantics.PtOn  Semantics_Inductives_HoleAcc.lean:110 *)
Definition CL_Semantics_PtOn_def:
  (CL_Semantics_PtOn : 'V CL_SetTheory_ops -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> bool)
    (L:'V CL_SetTheory_ops)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    (a:CL_Term_Term) <=>
    !(rho:num -> 'V) (rho':num -> 'V).
      R rho rho' ==>
      L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L rho a) ==>
      L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L rho' a)
End

(* Lean: ConLeche.Semantics.PtFreeOn  Semantics_Inductives_HoleAcc.lean:115 *)
Definition CL_Semantics_PtFreeOn_def:
  (CL_Semantics_PtFreeOn : 'V CL_SetTheory_ops -> (num -> num -> bool) -> ((num -> 'V) -> (num -> 'V) -> bool) -> bool)
    (L:'V CL_SetTheory_ops)
    (Q:num -> num -> bool)
    (R:(num -> 'V) -> (num -> 'V) -> bool) <=>
    !(rho:num -> 'V) (rho0:num -> 'V).
      R rho rho0 ==>
      (!(i:num) (vs:'V list).
         Q i (LENGTH vs) ==> ~L.Mem (CL_SetTheory_pt L) (FOLDL (CL_SetTheory_app L) (rho i) vs))
End

(* Lean: ConLeche.Semantics.FibTyOn  Semantics_Inductives_HoleAcc.lean:120 *)
Definition CL_Semantics_FibTyOn_def:
  (CL_Semantics_FibTyOn : 'V CL_SetTheory_ops -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> CL_Term_Term -> bool)
    (L:'V CL_SetTheory_ops)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    (D:CL_Term_Term)
    (B:CL_Term_Term) <=>
    !(rho:num -> 'V) (rho':num -> 'V).
      R rho rho' ==>
      (!(x:'V).
         L.Mem x (CL_Semantics_interp L rho D) ==>
         CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_cons x rho) B)) /\
      (!(x:'V).
         L.Mem x (CL_Semantics_interp L rho' D) ==>
         CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_cons x rho') B))
End

(* Lean: ConLeche.Semantics.shiftQ  Semantics_Inductives_HoleAcc.lean:126 *)
Definition CL_Semantics_shiftQ_def:
  ((CL_Semantics_shiftQ : (num -> num -> bool) -> num -> num -> bool) (Q:num -> num -> bool) 0 _ <=> F) /\
  ((CL_Semantics_shiftQ : (num -> num -> bool) -> num -> num -> bool) (Q:num -> num -> bool) (SUC (i:num))
     (n:num) <=>
     Q i n)
End

(* Lean: ConLeche.Semantics.FrameRel.underBoth  Semantics_Inductives_HoleAcc.lean:133 *)
Definition CL_Semantics_FrameRel_underBoth_def:
  (CL_Semantics_FrameRel_underBoth : 'V CL_SetTheory_ops -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term -> (num -> 'V) -> (num -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    (A:CL_Term_Term)
    (sigma:num -> 'V)
    (sigma':num -> 'V) =
    ?(x:'V) (rho:num -> 'V) (rho':num -> 'V).
      sigma = CL_Semantics_cons x rho /\
      sigma' = CL_Semantics_cons x rho' /\
      R rho rho' /\
      L.Mem x (CL_Semantics_interp L rho A) /\
      L.Mem x (CL_Semantics_interp L rho' A)
End

(* Lean: ConLeche.Semantics.FrameRel.Symm  Semantics_Inductives_HoleAcc.lean:139 *)
Definition CL_Semantics_FrameRel_Symm_def:
  (CL_Semantics_FrameRel_Symm : ((num -> 'V) -> (num -> 'V) -> bool) -> bool)
    (R:(num -> 'V) -> (num -> 'V) -> bool) <=>
    !(rho:num -> 'V) (rho':num -> 'V). R rho rho' ==> R rho' rho
End

(* Lean: ConLeche.Semantics.FrameRel.AgreesOff.underBoth  Semantics_Inductives_HoleAcc.lean:142 *)
Theorem CL_Semantics_FrameRel_AgreesOff_underBoth:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:(num -> 'V) -> (num -> 'V) -> bool) (P:num -> bool).
       CL_Semantics_FrameRel_AgreesOff R P ==>
       (!(A:CL_Term_Term).
          CL_Semantics_FrameRel_AgreesOff (CL_Semantics_FrameRel_underBoth L R A) (CL_Semantics_shiftP P)))
Proof
  rw [CL_Semantics_FrameRel_AgreesOff_def, CL_Semantics_FrameRel_underBoth_def] >>
  metis_tac [CL_Semantics_agreeOff_cons]
QED

(* Lean: ConLeche.Semantics.FrameRel.Symm.underBoth  Semantics_Inductives_HoleAcc.lean:147 *)
Theorem CL_Semantics_FrameRel_Symm_underBoth:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:(num -> 'V) -> (num -> 'V) -> bool).
       CL_Semantics_FrameRel_Symm R ==>
       (!(A:CL_Term_Term). CL_Semantics_FrameRel_Symm (CL_Semantics_FrameRel_underBoth L R A)))
Proof
  rw [CL_Semantics_FrameRel_Symm_def, CL_Semantics_FrameRel_underBoth_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.PtFreeOn.underBoth  Semantics_Inductives_HoleAcc.lean:155 *)
Theorem CL_Semantics_PtFreeOn_underBoth:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Q:num -> num -> bool) (R:(num -> 'V) -> (num -> 'V) -> bool).
       CL_Semantics_PtFreeOn L Q R ==>
       (!(A:CL_Term_Term).
          CL_Semantics_PtFreeOn L (CL_Semantics_shiftQ Q) (CL_Semantics_FrameRel_underBoth L R A)))
Proof
  rw [CL_Semantics_PtFreeOn_def, CL_Semantics_FrameRel_underBoth_def] >>
  Cases_on `i` >> fs [CL_Semantics_shiftQ_def, CL_Semantics_cons_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.SizeOn.const  Semantics_Inductives_HoleAcc.lean:165 *)
Theorem CL_Semantics_SizeOn_const:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (R:(num -> 'V) -> (num -> 'V) -> bool) (c:'V).
       L.Mem c (CL_SetTheory_tg L w) ==> CL_Semantics_SizeOn L w R (\(x:num -> 'V). c))
Proof
  simp [CL_Semantics_SizeOn_def, CL_Semantics_SmallAt_def]
QED

(* Lean: ConLeche.Semantics.ConstOn.accOn  Semantics_Inductives_HoleAcc.lean:168 *)
Theorem CL_Semantics_ConstOn_accOn:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Q:num -> num -> bool) (R:(num -> 'V) -> (num -> 'V) -> bool) (a:CL_Term_Term).
       CL_Semantics_ConstOn L R a ==> CL_Semantics_AccOn L w Q R (\(x:num -> 'V). CL_SetTheory_empty L) a)
Proof
  rw [CL_Semantics_AccOn_def, CL_Semantics_ConstOn_def] >>
  qexistsl_tac [`CL_SetTheory_empty L`, `\b. (0, [], CL_SetTheory_empty L)`] >>
  simp [CL_SetTheory_Subset_def, CL_SetTheory_not_mem_empty] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.AccOn.of_eqOn  Semantics_Inductives_HoleAcc.lean:177 *)
Theorem CL_Semantics_AccOn_of_eqOn:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Q:num -> num -> bool) (R:(num -> 'V) -> (num -> 'V) -> bool) (P:(num -> 'V) -> bool).
       (!(rho:num -> 'V) (rho':num -> 'V). R rho rho' ==> P rho /\ P rho') ==>
       (!(A:(num -> 'V) -> 'V) (a:CL_Term_Term) (b:CL_Term_Term).
          (!(rho:num -> 'V). P rho ==> CL_Semantics_interp L rho a = CL_Semantics_interp L rho b) ==>
          CL_Semantics_AccOn L w Q R A b ==>
          CL_Semantics_AccOn L w Q R A a))
Proof
  rw [CL_Semantics_AccOn_def] >>
  `!u v. R u v ==> CL_Semantics_interp L u a = CL_Semantics_interp L u b /\
                    CL_Semantics_interp L v a = CL_Semantics_interp L v b` by metis_tac [] >>
  qpat_x_assum `!u v. R u v ==> !z. _` (qspecl_then [`rho`, `rho0`] mp_tac) >>
  simp [] >> disch_then (qspec_then `x` mp_tac) >>
  `CL_Semantics_interp L rho a = CL_Semantics_interp L rho b` by metis_tac [] >>
  gvs [] >> strip_tac >> qexistsl_tac [`B`, `g`] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.skolem_occ  Semantics_Inductives_HoleAcc.lean:186 *)
Theorem CL_Semantics_skolem_occ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(SS:'V) (Q:'V -> 'V -> ('V -> num # ('V list # 'V)) -> bool).
       (!(a:'V). L.Mem a SS ==> (?(B:'V) (g:'V -> num # ('V list # 'V)). Q a B g)) ==>
       (?(Bf:'V -> 'V) (gf:'V -> 'V -> num # ('V list # 'V)). !(a:'V). L.Mem a SS ==> Q a (Bf a) (gf a)))
Proof
  rpt strip_tac >>
  qexistsl_tac [`\a. @B. ?g. Q a B g`, `\a. @g. Q a (@B. ?gg. Q a B gg) g`] >>
  rpt strip_tac >> BETA_TAC >>
  first_x_assum (qspec_then `a` (fn th =>
    let val h = ASSUME (lhand (concl th))
    in ACCEPT_TAC (SELECT_RULE (SELECT_RULE (MP th h))) end))
QED

(* Lean: ConLeche.Semantics.Occ.down  Semantics_Inductives_HoleAcc.lean:197 *)
Definition CL_Semantics_Occ_down_def:
  (CL_Semantics_Occ_down : num # ('V list # 'V) -> num # ('V list # 'V)) (oo:num # ('V list # 'V)) =
    (FST oo - 1, SND oo)
End

(* Lean: ConLeche.Semantics.holds_cons_down  Semantics_Inductives_HoleAcc.lean:200 *)
Theorem CL_Semantics_holds_cons_down:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(x:'V) (rho:num -> 'V) (oo:num # ('V list # 'V)).
       FST oo <> 0 ==>
       (CL_Semantics_Holds L (CL_Semantics_cons x rho) oo <=>
          CL_Semantics_Holds L rho (CL_Semantics_Occ_down oo)))
Proof
  rpt strip_tac >> PairCases_on `oo` >> Cases_on `oo0` >>
  fs [CL_Semantics_Holds_def, CL_Semantics_Occ_down_def, CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Semantics.small_of_mem_piSet  Semantics_Inductives_HoleAcc.lean:207 *)
Theorem CL_Semantics_small_of_mem_piSet:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(D:'V) (f:'V) (FF:'V -> 'V).
          L.Mem f (CL_SetTheory_piSet L D FF) ==>
          L.Mem f (CL_SetTheory_tg L w) ==>
          L.Mem D (CL_SetTheory_tg L w) /\
          (!(d:'V). L.Mem d D ==> L.Mem (CL_SetTheory_app L f d) (CL_SetTheory_tg L w))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_IsTGUniverse L.Mem (CL_SetTheory_tg L w)` by metis_tac [CL_SetTheory_tg_isTGUniverse] >>
  `!d. L.Mem d D ==> L.Mem (CL_SetTheory_kpair L d (CL_SetTheory_app L f d)) f` by (
    rpt strip_tac >>
    `L.Mem (CL_SetTheory_kpair L d (CL_SetTheory_app L f d))
        (CL_SetTheory_graph L (\x. CL_SetTheory_app L f x) D)` by
      (simp [CL_SetTheory_mem_graph] >> metis_tac []) >>
    `CL_SetTheory_graph L (\x. CL_SetTheory_app L f x) D = f` by
      metis_tac [CL_SetTheory_eq_graph_app_of_mem_piSet] >>
    metis_tac []) >>
  conj_tac
  >- (`L.Mem (L.sUnion (L.sUnion f)) (CL_SetTheory_tg L w)` by
        metis_tac [CL_IsTGUniverse_sUnion_mem] >>
      irule CL_IsTGUniverse_mem_of_subset_mem >> simp [] >>
      qexists_tac `L.sUnion (L.sUnion f)` >> simp [] >>
      simp [CL_SetTheory_Subset_def] >>
      `!z A. L.Mem z (L.sUnion A) <=> ?y. L.Mem y A /\ L.Mem z y` by fs [CL_SetTheory_def] >>
      rw [] >> qexists_tac `CL_SetTheory_sing L z` >> simp [CL_SetTheory_mem_sing] >>
      qexists_tac `CL_SetTheory_kpair L z (CL_SetTheory_app L f z)` >>
      conj_tac >- metis_tac [] >>
      simp [CL_SetTheory_kpair_def, CL_SetTheory_mem_upair_left]) >>
  rpt strip_tac >>
  `L.Mem (CL_SetTheory_kpair L d (CL_SetTheory_app L f d)) (CL_SetTheory_tg L w)` by
    metis_tac [CL_IsTGUniverse_transitive] >>
  `L.Mem (L.upair d (CL_SetTheory_app L f d)) (CL_SetTheory_tg L w)` by
    (irule CL_IsTGUniverse_transitive >> simp [] >>
     qexists_tac `CL_SetTheory_kpair L d (CL_SetTheory_app L f d)` >>
     simp [Once CL_SetTheory_kpair_def, CL_SetTheory_mem_upair_right]) >>
  metis_tac [CL_IsTGUniverse_transitive, CL_SetTheory_mem_upair_right]
QED

(* Lean: ConLeche.Semantics.piBound  Semantics_Inductives_HoleAcc.lean:223 *)
Definition CL_Semantics_piBound_def:
  (CL_Semantics_piBound : 'V CL_SetTheory_ops -> num -> CL_Term_Term -> ((num -> 'V) -> 'V) -> (num -> 'V) -> 'V)
    (L:'V CL_SetTheory_ops)
    (w:num)
    (D:CL_Term_Term)
    (Bb:(num -> 'V) -> 'V)
    (rho:num -> 'V) =
    if CL_Semantics_SmallAt L w (CL_Semantics_interp L rho D) then
      CL_SetTheory_sigmaPairs L (CL_Semantics_interp L rho D) (\(d:'V). Bb (CL_Semantics_cons d rho))
    else
      CL_SetTheory_empty L
End

(* Lean: ConLeche.Semantics.SmallAt.pt  Semantics_Inductives_HoleAcc.lean:229 *)
Theorem CL_Semantics_SmallAt_pt:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> (!(w:num). CL_Semantics_SmallAt L w (CL_SetTheory_pt L))
Proof
  rw [CL_Semantics_SmallAt_def] >>
  irule CL_IsTGUniverse_transitive >> simp [CL_SetTheory_tg_isTGUniverse] >> qexists_tac `CL_SetTheory_unitSet L` >>
  simp [CL_SetTheory_tg_isTGUniverse, CL_SetTheory_unitSet_mem_tg, CL_SetTheory_pt_mem_unitSet]
QED

Theorem holeacc_underBoth_intro[local]:
  CL_Semantics_ConstOn L R D /\ R rho rho' /\ L.Mem d (CL_Semantics_interp L rho D) ==>
    CL_Semantics_FrameRel_underBoth L R D (CL_Semantics_cons d rho) (CL_Semantics_cons d rho')
Proof
  rw [CL_Semantics_FrameRel_underBoth_def, CL_Semantics_ConstOn_def] >>
  qexistsl_tac [`d`, `rho`, `rho'`] >> metis_tac []
QED

Theorem holeacc_adm_down[local]:
  CL_Semantics_Adm (CL_Semantics_shiftQ Q) oo ==>
  FST oo <> 0 /\ CL_Semantics_Adm Q (CL_Semantics_Occ_down oo)
Proof
  PairCases_on `oo` >> Cases_on `oo0` >>
  simp [CL_Semantics_Adm_def, CL_Semantics_shiftQ_def, CL_Semantics_Occ_down_def]
QED

Theorem holeacc_forall_sigmaPairs[local]:
  !L A FF P. CL_SetTheory L ==>
  ((!p. L.Mem p (CL_SetTheory_sigmaPairs L A FF) ==> P p) <=>
   (!d b. L.Mem d A ==> L.Mem b (FF d) ==> P (CL_SetTheory_kpair L d b)))
Proof
  rpt gen_tac >> strip_tac >> simp [CL_SetTheory_mem_sigmaPairs] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.AccOn.pi  Semantics_Inductives_HoleAcc.lean:233 *)
Theorem CL_Semantics_AccOn_pi:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Q:num -> num -> bool) (R:(num -> 'V) -> (num -> 'V) -> bool) (D:CL_Term_Term) (B:CL_Term_Term).
       CL_Semantics_ConstOn L R D ==>
       (!(Bb:(num -> 'V) -> 'V).
          CL_Semantics_AccOn L w (CL_Semantics_shiftQ Q) (CL_Semantics_FrameRel_underBoth L R D) Bb B ==>
          CL_Semantics_FibTyOn L R D B ==>
          (w <> 0 ==> CL_Semantics_PtOn L (CL_Semantics_FrameRel_underBoth L R D) B) ==>
          CL_Semantics_AccOn L w Q R (CL_Semantics_piBound L w D Bb) (CL_Term_Term_pi D B)))
Proof
  rw [CL_Semantics_AccOn_def] >>
  rename1 `L.Mem f (CL_Semantics_interp L rho (CL_Term_Term_pi D B))` >>
  qabbrev_tac `AA = CL_Semantics_interp L rho D` >>
  qabbrev_tac `FF = \r d. CL_Semantics_interp L (CL_Semantics_cons d r) B` >>
  `!r. R rho r ==> CL_Semantics_interp L r (CL_Term_Term_pi D B) = CL_SetModel_piV L AA (FF r)` by
    (rw [Abbr `AA`, Abbr `FF`, CL_Semantics_interp_def] >>
     metis_tac [CL_Semantics_ConstOn_def]) >>
  `L.Mem f (CL_SetModel_piV L AA (FF rho))` by
    fs [Abbr `AA`, Abbr `FF`, CL_Semantics_interp_def] >>
  `!r. R rho r ==> !d. L.Mem d AA ==> CL_Semantics_FrameRel_underBoth L R D
        (CL_Semantics_cons d rho) (CL_Semantics_cons d r)` by
    metis_tac [holeacc_underBoth_intro, Abbr `AA`] >>
  `!d. L.Mem d AA ==> CL_SetTheory_IsTy L (FF rho d)` by
    (fs [Abbr `AA`, Abbr `FF`, CL_Semantics_FibTyOn_def] >> metis_tac []) >>
  `!r. R rho r ==> !d. L.Mem d AA ==> CL_SetTheory_IsTy L (FF r d)` by
    (rw [Abbr `AA`, Abbr `FF`] >> fs [CL_Semantics_FibTyOn_def, CL_Semantics_ConstOn_def] >>
     metis_tac []) >>
  `!d. L.Mem d AA ==> L.Mem (CL_SetTheory_app L f d) (FF rho d)` by
    metis_tac [CL_SetModel_app_mem_piV] >>
  `w <> 0 /\ f <> CL_SetTheory_pt L ==>
     L.Mem AA (CL_SetTheory_tg L w) /\
     (!d. L.Mem d AA ==> L.Mem (CL_SetTheory_app L f d) (CL_SetTheory_tg L w))` by
    (strip_tac >> irule CL_Semantics_small_of_mem_piSet >> fs [CL_Semantics_SmallAt_def] >>
     qexists_tac `FF rho` >> simp [] >> metis_tac [CL_SetModel_mem_piSet_of_mem_piV]) >>
  `CL_Semantics_piBound L w D Bb rho =
     if CL_Semantics_SmallAt L w AA then
       CL_SetTheory_sigmaPairs L AA (\d. Bb (CL_Semantics_cons d rho))
     else CL_SetTheory_empty L` by simp [CL_Semantics_piBound_def, Abbr `AA`] >>
  Cases_on `CL_Semantics_SmallAt L w AA` >> fs []
  >- (
    `!d. L.Mem d AA ==> CL_Semantics_SmallAt L w (CL_SetTheory_app L f d)` by
      (rw [CL_Semantics_SmallAt_def] >> Cases_on `f = CL_SetTheory_pt L` >>
       fs [CL_SetTheory_app_pt] >> metis_tac [CL_Semantics_SmallAt_pt, CL_Semantics_SmallAt_def]) >>
    `!d. L.Mem d AA ==> ?Sg g.
        CL_SetTheory_Subset L Sg (Bb (CL_Semantics_cons d rho)) /\
        (!b. L.Mem b Sg ==> CL_Semantics_Adm (CL_Semantics_shiftQ Q) (g b) /\
             CL_Semantics_Holds L (CL_Semantics_cons d rho) (g b)) /\
        (!s. CL_Semantics_FrameRel_underBoth L R D (CL_Semantics_cons d rho) s ==>
             (!b. L.Mem b Sg ==> CL_Semantics_Holds L s (g b)) ==>
             L.Mem (CL_SetTheory_app L f d) (CL_Semantics_interp L s B))` by (
      rpt strip_tac >>
      qpat_x_assum `!u v. CL_Semantics_FrameRel_underBoth L R D u v ==> _`
        (qspecl_then [`CL_Semantics_cons d rho`, `CL_Semantics_cons d rho0`] mp_tac) >>
      `CL_Semantics_FrameRel_underBoth L R D (CL_Semantics_cons d rho) (CL_Semantics_cons d rho0)` by metis_tac [] >>
      simp [] >> disch_then (qspec_then `CL_SetTheory_app L f d` mp_tac) >>
      `L.Mem (CL_SetTheory_app L f d) (CL_Semantics_interp L (CL_Semantics_cons d rho) B)` by
        fs [Abbr `FF`] >>
      `CL_Semantics_SmallAt L w (CL_SetTheory_app L f d)` by metis_tac [] >> simp []) >>
    pop_assum (fn th => qpat_assum `CL_SetTheory L` (fn hL =>
      let val (d,body) = dest_forall (concl th)
          val (mem,ex) = dest_imp body
          val (vs,pred) = strip_exists ex
          val rule = MATCH_MP CL_Semantics_skolem_occ hL
          val inst = BETA_RULE (SPECL [rand mem, list_mk_abs (d::vs,pred)] rule)
      in mp_tac (MP inst th) end)) >>
    strip_tac >>
    qexistsl_tac [`CL_SetTheory_sigmaPairs L AA Bf`,
      `\p. CL_Semantics_Occ_down (gf (CL_SetTheory_sfst L p) (CL_SetTheory_ssnd L p))`] >>
    simp [CL_SetTheory_Subset_def, holeacc_forall_sigmaPairs,
          CL_SetTheory_sfst_kpair, CL_SetTheory_ssnd_kpair] >>
    rpt conj_tac
    >- (rw [CL_SetTheory_mem_sigmaPairs] >> rename1 `L.Mem d AA` >>
        rename1 `L.Mem b (Bf d)` >> qexists_tac `d` >> simp [] >> qexists_tac `b` >>
        fs [CL_SetTheory_Subset_def] >> metis_tac [])
    >- (rpt strip_tac >> rename1 `L.Mem d AA` >> rename1 `L.Mem b (Bf d)` >>
        `CL_Semantics_Adm (CL_Semantics_shiftQ Q) (gf d b) /\
         CL_Semantics_Holds L (CL_Semantics_cons d rho) (gf d b)` by metis_tac [] >>
        metis_tac [holeacc_adm_down, CL_Semantics_holds_cons_down]) >>
    rpt strip_tac >>
    `CL_Semantics_interp L rho' (CL_Term_Term_pi D B) = CL_SetModel_piV L AA (FF rho')` by metis_tac [] >>
    `!d. L.Mem d AA ==> CL_SetTheory_IsTy L (FF rho' d)` by metis_tac [] >>
    qpat_assum `CL_SetTheory L` (fn hL =>
      qspecl_then [`AA`, `f`, `FF rho`, `FF rho'`] mp_tac
        (MATCH_MP CL_SetModel_mem_piV_of_app hL)) >>
    simp [] >> disch_then match_mp_tac >>
    rpt strip_tac >> rename1 `L.Mem d AA` >>
    qpat_x_assum `!a. L.Mem a AA ==> CL_SetTheory_Subset L (Bf a) _ /\ _`
      (qspec_then `d` mp_tac) >> simp [] >> strip_tac >>
    qpat_x_assum `!s. CL_Semantics_FrameRel_underBoth L R D (CL_Semantics_cons d rho) s ==> _`
      (qspec_then `CL_Semantics_cons d rho'` mp_tac) >>
    `CL_Semantics_FrameRel_underBoth L R D (CL_Semantics_cons d rho) (CL_Semantics_cons d rho')` by metis_tac [] >>
    simp [Abbr `FF`] >> disch_then irule >> rpt strip_tac >>
    metis_tac [holeacc_adm_down, CL_Semantics_holds_cons_down]) >>
  `w <> 0` by metis_tac [CL_Semantics_SmallAt_zero] >>
  `f = CL_SetTheory_pt L` by metis_tac [CL_Semantics_SmallAt_def] >>
  gvs [] >>
  qexistsl_tac [`CL_SetTheory_empty L`, `\b. (0, [], CL_SetTheory_empty L)`] >>
  simp [CL_SetTheory_Subset_def, CL_SetTheory_not_mem_empty] >>
  rpt strip_tac >>
  `CL_Semantics_interp L rho' (CL_Term_Term_pi D B) = CL_SetModel_piV L AA (FF rho')` by metis_tac [] >>
  simp [] >>
  `!d. L.Mem d AA ==> CL_SetTheory_IsTy L (FF rho' d)` by metis_tac [] >>
  simp [CL_SetModel_pt_mem_piV_iff] >>
  `!d. L.Mem d AA ==> L.Mem (CL_SetTheory_pt L) (FF rho d)` by
    metis_tac [CL_SetModel_pt_mem_piV_iff] >>
  fs [Abbr `FF`, CL_Semantics_PtOn_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.SizeOn.pi  Semantics_Inductives_HoleAcc.lean:310 *)
Theorem CL_Semantics_SizeOn_pi:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (R:(num -> 'V) -> (num -> 'V) -> bool) (D:CL_Term_Term).
       CL_Semantics_ConstOn L R D ==>
       (!(Bb:(num -> 'V) -> 'V).
          CL_Semantics_SizeOn L w (CL_Semantics_FrameRel_underBoth L R D) Bb ==>
          CL_Semantics_SizeOn L w R (CL_Semantics_piBound L w D Bb)))
Proof
  rw [CL_Semantics_SizeOn_def, CL_Semantics_SmallAt_def, CL_Semantics_piBound_def] >>
  IF_CASES_TAC >> simp [CL_SetTheory_empty_mem_tg] >>
  irule CL_IsTGUniverse_sigmaPairs_mem >>
  fs [CL_SetTheory_tg_isTGUniverse, CL_Semantics_SmallAt_def] >>
  metis_tac [holeacc_underBoth_intro]
QED

(* Lean: ConLeche.Semantics.AccOn.holeApp  Semantics_Inductives_HoleAcc.lean:321 *)
Theorem CL_Semantics_AccOn_holeApp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Q:num -> num -> bool) (R:(num -> 'V) -> (num -> 'V) -> bool) (h:num) (es:CL_Term_Term list).
       Q h (LENGTH es) ==>
       (!(e:CL_Term_Term). MEM e es ==> CL_Semantics_ConstOn L R e) ==>
       CL_Semantics_AccOn L w Q R (\(x:num -> 'V). CL_SetTheory_unitSet L)
         (CL_Term_Term_mkAppN (CL_Term_Term_bvar h) es))
Proof
  rw [CL_Semantics_AccOn_def, CL_Semantics_interp_mkAppN_foldl, CL_Semantics_interp_def] >>
  rename1 `R rho rho0` >> rename1 `CL_Semantics_SmallAt L w x` >>
  qexistsl_tac [`CL_SetTheory_unitSet L`, `\b. (h, MAP (CL_Semantics_interp L rho) es, x)`] >>
  simp [CL_SetTheory_Subset_def, CL_Semantics_Holds_def, CL_Semantics_Adm_def] >>
  rpt strip_tac >>
  `MAP (CL_Semantics_interp L rho) es = MAP (CL_Semantics_interp L rho') es` by
    (simp [MAP_EQ_f] >> metis_tac [CL_Semantics_ConstOn_def]) >>
  metis_tac [CL_SetTheory_pt_mem_unitSet]
QED
