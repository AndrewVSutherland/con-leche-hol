Theory CL3_SetModel_Access_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_SetTheory_Core CLT_SetTheory_Derive_Empty
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_LfpTuple
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Tg CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CLT_SetTheory_Derive_TypeU CL_SetTheory_Derive_Pt_1
  CL_SetTheory_Derive_Graphs_1 CL3_SetModel_Iter_1 CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_SetTheory_Derive_LfpFam_1 CL3_SetTheory_Derive_LfpFam_2
  CL3_SetTheory_Derive_LfpFam_3 CL3_SetTheory_Derive_TypeU_1 CL3_SetTheory_Derive_TypeU_2 CL3_SetModel_Access_1
  CL3_SetModel_Access_2 CL3_SetModel_Access_3 CL3_SetModel_Access_4 CL3_SetModel_Access_5 CL3_SetModel_Access_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.AccIter.mem_unionTup  SetModel_Access.lean:229 *)
Theorem CL_SetTheory_AccIter_mem_unionTup:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Is:num -> 'V) (A:'V) (FF:'V -> num -> 'V) (m:num) (i:'V) (y:'V).
       L.Mem i (Is m) ==>
       (L.Mem y (CL_SetTheory_app L (CL_SetTheory_AccIter_unionTup L Is A FF m) i) <=>
          (?(a:'V). L.Mem a A /\ L.Mem y (CL_SetTheory_app L (FF a m) i))))
Proof
  rpt strip_tac >>
  simp [CL_SetTheory_AccIter_unionTup_def, CL_SetTheory_app_famOf] >>
  fs [CL_SetTheory_def] >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.AccIter.closed_of_acc  SetModel_Access.lean:240 *)
Theorem CL_SetTheory_AccIter_closed_of_acc:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V) (A:'V).
       w <> 0 ==>
       L.Mem A (CL_SetTheory_tg L w) ==>
       CL_SetTheory_MapsTuple L w k Is Phi ==>
       CL_SetTheory_AccTuple L w k Is k Is Phi A ==>
       (?(L1:num -> 'V). CL_SetTheory_IsClosedTuple L w k Is Phi L1))
Proof
  rpt strip_tac >>
  qabbrev_tac `Lim = CL_SetTheory_AccIter_limTup L Is Phi A` >>
  `CL_SetTheory_InTupleSpace L w k Is Lim` by
    (unabbrev_all_tac >> metis_tac [CL_SetTheory_AccIter_limTup_mem]) >>
  qexists_tac `Lim` >>
  simp [CL_SetTheory_IsClosedTuple_def, CL_SetTheory_TupleLe_def,
        CL_SetTheory_FamLe_def, CL_SetTheory_Subset_def] >>
  rpt strip_tac >>
  qpat_x_assum `CL_SetTheory_AccTuple _ _ _ _ _ _ _ _`
    (mp_tac o Q.SPEC `Lim` o REWRITE_RULE [CL_SetTheory_AccTuple_def]) >>
  simp [] >> disch_then (mp_tac o Q.SPEC `m`) >>
  simp [] >> disch_then (mp_tac o Q.SPEC `i`) >>
  simp [] >> disch_then (mp_tac o Q.SPEC `z`) >>
  simp [] >> rpt strip_tac >>
  `!a. L.Mem a B ==> ?tt. L.Mem (SND (SND (g a)))
       (CL_SetTheory_app L (CL_SetTheory_AccIter_stage L Is Phi A tt (FST (g a)))
                          (FST (SND (g a))))` by
    (rpt strip_tac >>
     `CL_SetTheory_InTup L k Is Lim (g a)` by fs [] >>
     fs [CL_SetTheory_InTup_def] >>
     unabbrev_all_tac >>
     metis_tac [CL_SetTheory_AccIter_mem_limTup]) >>
  qabbrev_tac `ff = \a. @tt. L.Mem (SND (SND (g a)))
       (CL_SetTheory_app L (CL_SetTheory_AccIter_stage L Is Phi A tt (FST (g a)))
                          (FST (SND (g a))))` >>
  simp [Abbr `Lim`, CL_SetTheory_AccIter_mem_limTup] >>
  qexists_tac `CL_SetTheory_BT_node ff` >>
  simp [CL_SetTheory_AccIter_stage_node] >>
  qpat_x_assum `!X'. _ ==> _ ==> _` irule >>
  conj_tac
  >- (rpt strip_tac >>
      `CL_SetTheory_InTup L k Is (CL_SetTheory_AccIter_limTup L Is Phi A) (g a)` by fs [] >>
      fs [CL_SetTheory_InTup_def] >>
      simp [CL_SetTheory_AccIter_mem_unionTup] >>
      qexists_tac `a` >>
      `L.Mem a A` by fs [CL_SetTheory_Subset_def] >>
      simp [Abbr `ff`] >>
      qpat_x_assum `!a. _ ==> ?tt. _` (mp_tac o Q.SPEC `a`) >>
      simp [] >> disch_then (ACCEPT_TAC o SELECT_RULE)) >>
  rw [CL_SetTheory_InTupleSpace_def, CL_SetTheory_AccIter_unionTup_def] >>
  irule CL_SetTheory_famOf_mem_famSpace >> simp [] >>
  rpt strip_tac >> irule CL_SetTheory_strictU_famUnion_mem >> simp [] >>
  rpt strip_tac >>
  `CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_AccIter_stage L Is Phi A (ff a))` by
    metis_tac [CL_SetTheory_AccIter_stage_mem] >>
  fs [CL_SetTheory_InTupleSpace_def] >> metis_tac [CL_SetTheory_famSpace_app]
QED

(* Lean: ConLeche.SetTheory.closedTuple_zero  SetModel_Access.lean:273 *)
Theorem CL_SetTheory_closedTuple_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V).
       CL_SetTheory_MapsTuple L 0 k Is Phi ==> (?(L1:num -> 'V). CL_SetTheory_IsClosedTuple L 0 k Is Phi L1))
Proof
  rpt strip_tac >>
  qabbrev_tac `Top = \m. CL_SetTheory_famOf L (\i. CL_SetTheory_unitSet L) (Is m)` >>
  `CL_SetTheory_InTupleSpace L 0 k Is Top` by
    (rw [Abbr `Top`, CL_SetTheory_InTupleSpace_def] >>
     irule CL_SetTheory_famOf_mem_famSpace >>
     simp [CL_SetTheory_unitSet_mem_strictU_zero]) >>
  qexists_tac `Top` >>
  simp [CL_SetTheory_IsClosedTuple_def, CL_SetTheory_TupleLe_def,
        CL_SetTheory_FamLe_def, CL_SetTheory_Subset_def] >>
  rpt strip_tac >>
  `CL_SetTheory_InTupleSpace L 0 k Is (Phi Top)` by
    fs [CL_SetTheory_MapsTuple_def] >>
  `L.Mem (Phi Top m) (CL_SetTheory_famSpace L 0 (Is m))` by
    fs [CL_SetTheory_InTupleSpace_def] >>
  `L.Mem (CL_SetTheory_app L (Phi Top m) i) (CL_SetTheory_strictU L 0)` by
    metis_tac [CL_SetTheory_famSpace_app] >>
  simp [Abbr `Top`, CL_SetTheory_app_famOf] >>
  metis_tac [CL_SetTheory_strictU_zero, CL_SetTheory_mem_univZero, CL_SetTheory_Subset_def]
QED

(* Lean: ConLeche.SetTheory.AccW  SetModel_Access.lean:286 *)
Definition CL_SetTheory_AccW_def:
  (CL_SetTheory_AccW : 'V CL_SetTheory_ops -> num -> num -> (num -> 'V) -> ((num -> 'V) -> num -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (w:num)
    (k:num)
    (Is:num -> 'V)
    (Phi:(num -> 'V) -> num -> 'V) <=>
    ?(A:'V). (w <> 0 ==> L.Mem A (CL_SetTheory_tg L w)) /\ CL_SetTheory_AccTuple L w k Is k Is Phi A
End

(* Lean: ConLeche.SetTheory.AccW.closed  SetModel_Access.lean:296 *)
Theorem CL_SetTheory_AccW_closed:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V).
       CL_SetTheory_AccW L w k Is Phi ==>
       CL_SetTheory_MapsTuple L w k Is Phi ==>
       (?(L1:num -> 'V). CL_SetTheory_IsClosedTuple L w k Is Phi L1))
Proof
  rpt strip_tac >> Cases_on `w = 0` >>
  fs [CL_SetTheory_AccW_def] >>
  metis_tac [CL_SetTheory_closedTuple_zero, CL_SetTheory_AccIter_closed_of_acc]
QED

(* Lean: ConLeche.SetTheory.AccTuple.monoTuple  SetModel_Access.lean:307 *)
Theorem CL_SetTheory_AccTuple_monoTuple:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V) (A:'V).
       CL_SetTheory_AccTuple L w k Is k Is Phi A ==> CL_SetTheory_MonoTuple L w k Is Phi)
Proof
  rw [CL_SetTheory_MonoTuple_def, CL_SetTheory_TupleLe_def,
      CL_SetTheory_FamLe_def, CL_SetTheory_Subset_def] >>
  qpat_x_assum `CL_SetTheory_AccTuple _ _ _ _ _ _ _ _`
    (mp_tac o Q.SPECL [`X`] o REWRITE_RULE [CL_SetTheory_AccTuple_def]) >>
  simp [] >>
  disch_then (mp_tac o Q.SPEC `m`) >> simp [] >>
  disch_then (mp_tac o Q.SPEC `i`) >> simp [] >>
  disch_then (mp_tac o Q.SPEC `z`) >> simp [] >>
  rpt strip_tac >>
  qpat_x_assum `!X'. _ ==> _ ==> _` (mp_tac o Q.SPEC `Y`) >> simp [] >> disch_then match_mp_tac >>
  fs [CL_SetTheory_InTup_def] >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.AccW.mono  SetModel_Access.lean:313 *)
Theorem CL_SetTheory_AccW_mono:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V).
       CL_SetTheory_AccW L w k Is Phi ==> CL_SetTheory_MonoTuple L w k Is Phi)
Proof
  rw [CL_SetTheory_AccW_def] >> metis_tac [CL_SetTheory_AccTuple_monoTuple]
QED

(* Lean: ConLeche.SetTheory.mem_glue  SetModel_Access.lean:341 *)
Theorem CL_SetTheory_mem_glue:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(B0:'V) (Bf:'V -> 'V) (p:'V).
       L.Mem p (CL_SetTheory_sigmaPairs L B0 Bf) <=>
         (?(a:'V). L.Mem a B0 /\ (?(q:'V). L.Mem q (Bf a) /\ p = CL_SetTheory_kpair L a q)))
Proof
  simp [CL_SetTheory_mem_sigmaPairs]
QED

(* Lean: ConLeche.SetTheory.ItemIn  SetModel_Access.lean:595 *)
Definition CL_SetTheory_ItemIn_def:
  ((CL_SetTheory_ItemIn : 'V CL_SetTheory_ops -> num -> (num -> bool) -> ('P -> 'OO -> bool) -> (num -> 'V) -> 'P -> (num -> 'V) -> 'OO + (num # ('V # 'V)) -> bool)
     (L:'V CL_SetTheory_ops)
     (kY:num)
     (G:num -> bool)
     (HasP:'P -> 'OO -> bool)
     (IsY:num -> 'V)
     (p:'P)
     (Y:num -> 'V)
     (INL (oo:'OO)) <=>
     HasP p oo) /\
  ((CL_SetTheory_ItemIn : 'V CL_SetTheory_ops -> num -> (num -> bool) -> ('P -> 'OO -> bool) -> (num -> 'V) -> 'P -> (num -> 'V) -> 'OO + (num # ('V # 'V)) -> bool)
     (L:'V CL_SetTheory_ops)
     (kY:num)
     (G:num -> bool)
     (HasP:'P -> 'OO -> bool)
     (IsY:num -> 'V)
     (p:'P)
     (Y:num -> 'V)
     (INR (t:num # ('V # 'V))) <=>
     G (FST t) /\ CL_SetTheory_InTup L kY IsY Y t)
End

(* Lean: ConLeche.SetTheory.AccJointG  SetModel_Access.lean:602 *)
Definition CL_SetTheory_AccJointG_def:
  (CL_SetTheory_AccJointG : 'V CL_SetTheory_ops -> num -> num -> ('P -> num -> 'V) -> ('P -> bool) -> ('P -> 'P -> bool) -> ('P -> 'OO -> bool) -> (num -> bool) -> ('P -> (num -> 'V) -> num -> 'V) -> ('P -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (w:num)
    (kY:num)
    (IsY:'P -> num -> 'V)
    (Sp:'P -> bool)
    (Rp:'P -> 'P -> bool)
    (HasP:'P -> 'OO -> bool)
    (G:num -> bool)
    (Theta:'P -> (num -> 'V) -> num -> 'V)
    (A:'P -> 'V) <=>
    !(p:'P) (Y:num -> 'V).
      Sp p ==>
      CL_SetTheory_InTupleSpace L w kY (IsY p) Y ==>
      (!(m:num).
         m < kY ==>
         G m ==>
         (!(i:'V).
            L.Mem i (IsY p m) ==>
            (!(x:'V).
               L.Mem x (CL_SetTheory_app L (Theta p Y m) i) ==>
               (?(B:'V) (g:'V -> 'OO + (num # ('V # 'V))).
                  CL_SetTheory_Subset L B (A p) /\
                  (!(b:'V). L.Mem b B ==> CL_SetTheory_ItemIn L kY G HasP (IsY p) p Y (g b)) /\
                  (!(p':'P) (Y':num -> 'V).
                     Rp p p' ==>
                     Sp p' ==>
                     CL_SetTheory_InTupleSpace L w kY (IsY p') Y' ==>
                     (!(b:'V). L.Mem b B ==> CL_SetTheory_ItemIn L kY G HasP (IsY p') p' Y' (g b)) ==>
                     L.Mem x (CL_SetTheory_app L (Theta p' Y' m) i))))))
End
