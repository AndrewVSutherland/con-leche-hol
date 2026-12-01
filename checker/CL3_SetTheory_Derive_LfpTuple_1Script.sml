Theory CL3_SetTheory_Derive_LfpTuple_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Core CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_LfpTuple
  CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Sep
  CL_SetTheory_Derive_Sep_1 CL_SetTheory_Core_1 CL3_SetTheory_Derive_LfpFam_1 CL3_SetTheory_Derive_LfpFam_2
  CL3_SetTheory_Derive_LfpFam_3 CL3_SetTheory_Derive_TypeU_1 CL3_SetTheory_Derive_TypeU_2 CL3_SetTheory_Core_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.InTupleSpaceU  SetTheory_Derive_LfpTuple.lean:44 *)
Definition CL_SetTheory_InTupleSpaceU_def:
  (CL_SetTheory_InTupleSpaceU : 'V CL_SetTheory_ops -> num -> num -> (num -> 'V) -> (num -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (w:num)
    (k:num)
    (Is:num -> 'V)
    (X:num -> 'V) <=>
    !(m:num). m < k ==> L.Mem (X m) (CL_SetTheory_famSpaceIn L (CL_SetTheory_univ L w) (Is m))
End

(* Lean: ConLeche.SetTheory.InTupleSpace.toU  SetTheory_Derive_LfpTuple.lean:51 *)
Theorem CL_SetTheory_InTupleSpace_toU:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (X:num -> 'V).
       CL_SetTheory_InTupleSpace L w k Is X ==> CL_SetTheory_InTupleSpaceU L w k Is X)
Proof
  rw [CL_SetTheory_InTupleSpace_def, CL_SetTheory_InTupleSpaceU_def] >>
  metis_tac [CL_SetTheory_famSpace_subset_univ, CL_SetTheory_Subset_def]
QED

(* Lean: ConLeche.SetTheory.TupleLe.refl  SetTheory_Derive_LfpTuple.lean:59 *)
Theorem CL_SetTheory_TupleLe_refl:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(k:num) (Is:num -> 'V) (X:num -> 'V). CL_SetTheory_TupleLe L k Is X X)
Proof
  simp [CL_SetTheory_TupleLe_def, CL_SetTheory_FamLe_refl]
QED

(* Lean: ConLeche.SetTheory.MonoTuple  SetTheory_Derive_LfpTuple.lean:66 *)
Definition CL_SetTheory_MonoTuple_def:
  (CL_SetTheory_MonoTuple : 'V CL_SetTheory_ops -> num -> num -> (num -> 'V) -> ((num -> 'V) -> num -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (w:num)
    (k:num)
    (Is:num -> 'V)
    (Phi:(num -> 'V) -> num -> 'V) <=>
    !(X:num -> 'V) (Y:num -> 'V).
      CL_SetTheory_InTupleSpace L w k Is X ==>
      CL_SetTheory_InTupleSpace L w k Is Y ==>
      CL_SetTheory_TupleLe L k Is X Y ==>
      CL_SetTheory_TupleLe L k Is (Phi X) (Phi Y)
End

(* Lean: ConLeche.SetTheory.MapsTuple  SetTheory_Derive_LfpTuple.lean:71 *)
Definition CL_SetTheory_MapsTuple_def:
  (CL_SetTheory_MapsTuple : 'V CL_SetTheory_ops -> num -> num -> (num -> 'V) -> ((num -> 'V) -> num -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (w:num)
    (k:num)
    (Is:num -> 'V)
    (Phi:(num -> 'V) -> num -> 'V) <=>
    !(X:num -> 'V). CL_SetTheory_InTupleSpace L w k Is X ==> CL_SetTheory_InTupleSpace L w k Is (Phi X)
End

(* Lean: ConLeche.SetTheory.lfpTuple_of_not  SetTheory_Derive_LfpTuple.lean:93 *)
Theorem CL_SetTheory_lfpTuple_of_not:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V).
       ~(?(L1:num -> 'V). CL_SetTheory_IsClosedTuple L w k Is Phi L1) ==>
       (!(m:num).
          CL_SetTheory_lfpTuple L w k Is Phi m = CL_SetTheory_famOf L (\(x:'V). CL_SetTheory_empty L) (Is m)))
Proof
  simp [CL_SetTheory_lfpTuple_def]
QED

(* Lean: ConLeche.SetTheory.forall_of_mem_app_lfpTuple  SetTheory_Derive_LfpTuple.lean:97 *)
Theorem CL_SetTheory_forall_of_mem_app_lfpTuple:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V).
       (?(L1:num -> 'V). CL_SetTheory_IsClosedTuple L w k Is Phi L1) ==>
       (!(m:num) (i:'V) (x:'V).
          L.Mem i (Is m) ==>
          L.Mem x (CL_SetTheory_app L (CL_SetTheory_lfpTuple L w k Is Phi m) i) ==>
          (!(X:num -> 'V).
             CL_SetTheory_IsClosedTuple L w k Is Phi X ==> L.Mem x (CL_SetTheory_app L (X m) i))))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >>
  simp [CL_SetTheory_lfpTuple_def, CL_SetTheory_app_famOf] >>
  strip_tac >>
  drule_all CL_SetTheory_mem_of_mem_dropTo >>
  simp [CL_SetTheory_mem_sep]
QED

(* Lean: ConLeche.SetTheory.subset_app_lfpTuple  SetTheory_Derive_LfpTuple.lean:104 *)
Theorem CL_SetTheory_subset_app_lfpTuple:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V).
       (?(L1:num -> 'V). CL_SetTheory_IsClosedTuple L w k Is Phi L1) ==>
       (!(m:num).
          m < k ==>
          (!(i:'V) (Y:'V).
             L.Mem i (Is m) ==>
             L.Mem Y (CL_SetTheory_strictU L w) ==>
             (!(X:num -> 'V).
                CL_SetTheory_IsClosedTuple L w k Is Phi X ==>
                CL_SetTheory_Subset L Y (CL_SetTheory_app L (X m) i)) ==>
             CL_SetTheory_Subset L Y (CL_SetTheory_app L (CL_SetTheory_lfpTuple L w k Is Phi m) i))))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  rpt strip_tac >> first_assum (assume_tac o SELECT_RULE) >>
  simp [CL_SetTheory_lfpTuple_def, CL_SetTheory_app_famOf] >>
  irule CL_SetTheory_subset_dropTo >>
  simp [CL_SetTheory_strictU_dropClosed] >> conj_tac
  >- (rw [CL_SetTheory_Subset_def, CL_SetTheory_mem_sep] >>
      metis_tac [CL_SetTheory_Subset_def]) >>
  qexists_tac `CL_SetTheory_app L ((@X. CL_SetTheory_IsClosedTuple L w k Is Phi X) m) i` >>
  simp [CL_SetTheory_sep_subset] >>
  fs [CL_SetTheory_IsClosedTuple_def, CL_SetTheory_InTupleSpace_def] >>
  metis_tac [CL_SetTheory_famSpace_app]
QED

(* Lean: ConLeche.SetTheory.lfpTuple_le  SetTheory_Derive_LfpTuple.lean:116 *)
Theorem CL_SetTheory_lfpTuple_le:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V) (X:num -> 'V).
       CL_SetTheory_IsClosedTuple L w k Is Phi X ==>
       CL_SetTheory_TupleLe L k Is (CL_SetTheory_lfpTuple L w k Is Phi) X)
Proof
  rw [CL_SetTheory_TupleLe_def, CL_SetTheory_FamLe_def, CL_SetTheory_Subset_def] >>
  metis_tac [CL_SetTheory_forall_of_mem_app_lfpTuple]
QED

(* Lean: ConLeche.SetTheory.lfpTuple_mem  SetTheory_Derive_LfpTuple.lean:122 *)
Theorem CL_SetTheory_lfpTuple_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V).
       CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_lfpTuple L w k Is Phi))
Proof
  rw [CL_SetTheory_InTupleSpace_def, CL_SetTheory_lfpTuple_def] >>
  IF_CASES_TAC >> irule CL_SetTheory_famOf_mem_famSpace >>
  simp [CL_SetTheory_dropTo_mem, CL_SetTheory_empty_mem_strictU]
QED

(* Lean: ConLeche.SetTheory.lfpTuple_closed  SetTheory_Derive_LfpTuple.lean:132 *)
Theorem CL_SetTheory_lfpTuple_closed:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V).
       (?(L1:num -> 'V). CL_SetTheory_IsClosedTuple L w k Is Phi L1) ==>
       CL_SetTheory_MonoTuple L w k Is Phi ==>
       CL_SetTheory_MapsTuple L w k Is Phi ==>
       CL_SetTheory_TupleLe L k Is (Phi (CL_SetTheory_lfpTuple L w k Is Phi))
         (CL_SetTheory_lfpTuple L w k Is Phi))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  rpt strip_tac >>
  `CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_lfpTuple L w k Is Phi)` by
    simp [CL_SetTheory_lfpTuple_mem] >>
  `CL_SetTheory_InTupleSpace L w k Is (Phi (CL_SetTheory_lfpTuple L w k Is Phi))` by
    fs [CL_SetTheory_MapsTuple_def] >>
  simp [CL_SetTheory_TupleLe_def, CL_SetTheory_FamLe_def] >>
  gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  irule CL_SetTheory_subset_app_lfpTuple >> simp [] >> conj_tac
  >- (rpt strip_tac >>
      `CL_SetTheory_TupleLe L k Is (CL_SetTheory_lfpTuple L w k Is Phi) X` by
        (irule CL_SetTheory_lfpTuple_le >> simp []) >>
      `CL_SetTheory_TupleLe L k Is (Phi (CL_SetTheory_lfpTuple L w k Is Phi)) (Phi X)` by
        fs [CL_SetTheory_MonoTuple_def, CL_SetTheory_IsClosedTuple_def] >>
      irule CL_SetTheory_Subset_trans >> simp [] >>
      qexists_tac `CL_SetTheory_app L (Phi X m) i` >>
      fs [CL_SetTheory_IsClosedTuple_def, CL_SetTheory_TupleLe_def, CL_SetTheory_FamLe_def]) >>
  drule_then (qspecl_then [`w`, `Is m`, `Phi (CL_SetTheory_lfpTuple L w k Is Phi) m`, `i`]
    irule) CL_SetTheory_famSpace_app >> fs [CL_SetTheory_InTupleSpace_def]
QED

(* Lean: ConLeche.SetTheory.lfpTuple_fixed  SetTheory_Derive_LfpTuple.lean:145 *)
Theorem CL_SetTheory_lfpTuple_fixed:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V).
       (?(L1:num -> 'V). CL_SetTheory_IsClosedTuple L w k Is Phi L1) ==>
       CL_SetTheory_MonoTuple L w k Is Phi ==>
       CL_SetTheory_MapsTuple L w k Is Phi ==>
       CL_SetTheory_TupleLe L k Is (CL_SetTheory_lfpTuple L w k Is Phi)
         (Phi (CL_SetTheory_lfpTuple L w k Is Phi)))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  rpt strip_tac >> irule CL_SetTheory_lfpTuple_le >>
  `CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_lfpTuple L w k Is Phi)` by
    simp [CL_SetTheory_lfpTuple_mem] >>
  `CL_SetTheory_InTupleSpace L w k Is (Phi (CL_SetTheory_lfpTuple L w k Is Phi))` by
    fs [CL_SetTheory_MapsTuple_def] >>
  `CL_SetTheory_TupleLe L k Is (Phi (CL_SetTheory_lfpTuple L w k Is Phi))
     (CL_SetTheory_lfpTuple L w k Is Phi)` by
    simp [CL_SetTheory_lfpTuple_closed] >>
  fs [CL_SetTheory_IsClosedTuple_def, CL_SetTheory_MonoTuple_def]
QED

(* Lean: ConLeche.SetTheory.app_lfpTuple_eq  SetTheory_Derive_LfpTuple.lean:153 *)
Theorem CL_SetTheory_app_lfpTuple_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V).
       (?(L1:num -> 'V). CL_SetTheory_IsClosedTuple L w k Is Phi L1) ==>
       CL_SetTheory_MonoTuple L w k Is Phi ==>
       CL_SetTheory_MapsTuple L w k Is Phi ==>
       (!(m:num).
          m < k ==>
          (!(i:'V).
             L.Mem i (Is m) ==>
             CL_SetTheory_app L (Phi (CL_SetTheory_lfpTuple L w k Is Phi) m) i =
               CL_SetTheory_app L (CL_SetTheory_lfpTuple L w k Is Phi m) i)))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  rpt strip_tac >> drule_then irule CL_SetTheory_Subset_antisymm >> simp [] >>
  `CL_SetTheory_TupleLe L k Is (Phi (CL_SetTheory_lfpTuple L w k Is Phi))
     (CL_SetTheory_lfpTuple L w k Is Phi)` by
    simp [CL_SetTheory_lfpTuple_closed] >>
  `CL_SetTheory_TupleLe L k Is (CL_SetTheory_lfpTuple L w k Is Phi)
     (Phi (CL_SetTheory_lfpTuple L w k Is Phi))` by
    simp [CL_SetTheory_lfpTuple_fixed] >>
  fs [CL_SetTheory_TupleLe_def, CL_SetTheory_FamLe_def]
QED

(* Lean: ConLeche.SetTheory.lfpTuple_eq  SetTheory_Derive_LfpTuple.lean:160 *)
Theorem CL_SetTheory_lfpTuple_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V).
       (?(L1:num -> 'V). CL_SetTheory_IsClosedTuple L w k Is Phi L1) ==>
       CL_SetTheory_MonoTuple L w k Is Phi ==>
       CL_SetTheory_MapsTuple L w k Is Phi ==>
       (!(m:num).
          m < k ==> Phi (CL_SetTheory_lfpTuple L w k Is Phi) m = CL_SetTheory_lfpTuple L w k Is Phi m))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  disch_tac >> disch_tac >> gen_tac >> disch_tac >>
  drule_then (qspecl_then [`w`, `Is m`, `Phi (CL_SetTheory_lfpTuple L w k Is Phi) m`,
    `CL_SetTheory_lfpTuple L w k Is Phi m`] irule) CL_SetTheory_famSpace_ext >>
  `CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_lfpTuple L w k Is Phi)` by
    simp [CL_SetTheory_lfpTuple_mem] >>
  `CL_SetTheory_InTupleSpace L w k Is (Phi (CL_SetTheory_lfpTuple L w k Is Phi))` by
    fs [CL_SetTheory_MapsTuple_def] >>
  fs [CL_SetTheory_InTupleSpace_def] >>
  gen_tac >> disch_tac >> irule CL_SetTheory_app_lfpTuple_eq >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.sepTuple  SetTheory_Derive_LfpTuple.lean:167 *)
Definition CL_SetTheory_sepTuple_def:
  (CL_SetTheory_sepTuple : 'V CL_SetTheory_ops -> num -> num -> (num -> 'V) -> ((num -> 'V) -> num -> 'V) -> (num -> 'V -> 'V -> bool) -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (w:num)
    (k:num)
    (Is:num -> 'V)
    (Phi:(num -> 'V) -> num -> 'V)
    (P:num -> 'V -> 'V -> bool)
    (m:num) =
    CL_SetTheory_famOf L
      (\(i:'V).
         CL_SetTheory_dropTo L (CL_SetTheory_strictU L w)
           (CL_SetTheory_sep L (CL_SetTheory_app L (CL_SetTheory_lfpTuple L w k Is Phi m) i) (P m i)))
      (Is m)
End

(* Lean: ConLeche.SetTheory.sepTuple_mem  SetTheory_Derive_LfpTuple.lean:173 *)
Theorem CL_SetTheory_sepTuple_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V) (P:num -> 'V -> 'V -> bool).
       CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_sepTuple L w k Is Phi P))
Proof
  rw [CL_SetTheory_InTupleSpace_def, CL_SetTheory_sepTuple_def] >>
  irule CL_SetTheory_famOf_mem_famSpace >>
  simp [CL_SetTheory_dropTo_mem, CL_SetTheory_empty_mem_strictU]
QED

(* Lean: ConLeche.SetTheory.mem_app_sepTuple_imp  SetTheory_Derive_LfpTuple.lean:178 *)
Theorem CL_SetTheory_mem_app_sepTuple_imp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V) (P:num -> 'V -> 'V -> bool) (m:num) (i:'V) (y:'V).
       L.Mem i (Is m) ==>
       L.Mem y (CL_SetTheory_app L (CL_SetTheory_sepTuple L w k Is Phi P m) i) ==>
       L.Mem y (CL_SetTheory_app L (CL_SetTheory_lfpTuple L w k Is Phi m) i) /\ P m i y)
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  simp [CL_SetTheory_sepTuple_def, CL_SetTheory_app_famOf] >>
  strip_tac >> drule_all CL_SetTheory_mem_of_mem_dropTo >> simp [CL_SetTheory_mem_sep]
QED

(* Lean: ConLeche.SetTheory.sepTuple_le  SetTheory_Derive_LfpTuple.lean:187 *)
Theorem CL_SetTheory_sepTuple_le:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V) (P:num -> 'V -> 'V -> bool).
       CL_SetTheory_TupleLe L k Is (CL_SetTheory_sepTuple L w k Is Phi P)
         (CL_SetTheory_lfpTuple L w k Is Phi))
Proof
  rw [CL_SetTheory_TupleLe_def, CL_SetTheory_FamLe_def, CL_SetTheory_Subset_def] >>
  metis_tac [CL_SetTheory_mem_app_sepTuple_imp]
QED
