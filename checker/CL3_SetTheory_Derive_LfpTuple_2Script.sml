Theory CL3_SetTheory_Derive_LfpTuple_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Sep_1
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Core CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_Sep
  CLT_SetTheory_Derive_Empty CL3_SetTheory_Derive_LfpFam_1 CL3_SetTheory_Derive_LfpFam_2
  CL3_SetTheory_Derive_LfpFam_3 CL3_SetTheory_Derive_LfpTuple_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.lfpTuple_induction  SetTheory_Derive_LfpTuple.lean:192 *)
Theorem CL_SetTheory_lfpTuple_induction:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V).
       (?(L1:num -> 'V). CL_SetTheory_IsClosedTuple L w k Is Phi L1) ==>
       CL_SetTheory_MonoTuple L w k Is Phi ==>
       CL_SetTheory_MapsTuple L w k Is Phi ==>
       (!(P:num -> 'V -> 'V -> bool).
          (!(m:num).
             m < k ==>
             (!(i:'V).
                L.Mem i (Is m) ==>
                (!(x:'V).
                   L.Mem x (CL_SetTheory_app L (Phi (CL_SetTheory_sepTuple L w k Is Phi P) m) i) ==> P m i x))) ==>
          (!(m:num).
             m < k ==>
             (!(i:'V).
                L.Mem i (Is m) ==>
                (!(x:'V). L.Mem x (CL_SetTheory_app L (CL_SetTheory_lfpTuple L w k Is Phi m) i) ==> P m i x)))))
Proof
  rpt strip_tac >>
  `CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_sepTuple L w k Is Phi P)` by
    metis_tac [CL_SetTheory_sepTuple_mem] >>
  `CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_lfpTuple L w k Is Phi)` by
    metis_tac [CL_SetTheory_lfpTuple_mem] >>
  `CL_SetTheory_InTupleSpace L w k Is (Phi (CL_SetTheory_sepTuple L w k Is Phi P))` by
    fs [CL_SetTheory_MapsTuple_def] >>
  `CL_SetTheory_TupleLe L k Is (Phi (CL_SetTheory_sepTuple L w k Is Phi P))
      (Phi (CL_SetTheory_lfpTuple L w k Is Phi))` by
    fs [CL_SetTheory_MonoTuple_def, CL_SetTheory_sepTuple_le] >>
  `CL_SetTheory_TupleLe L k Is (Phi (CL_SetTheory_lfpTuple L w k Is Phi))
      (CL_SetTheory_lfpTuple L w k Is Phi)` by
    metis_tac [CL_SetTheory_lfpTuple_closed] >>
  `CL_SetTheory_IsClosedTuple L w k Is Phi (CL_SetTheory_sepTuple L w k Is Phi P)` by
    (simp [CL_SetTheory_IsClosedTuple_def, CL_SetTheory_TupleLe_def,
           CL_SetTheory_FamLe_def] >>
     rpt strip_tac >>
     simp [CL_SetTheory_sepTuple_def, CL_SetTheory_app_famOf] >>
     irule CL_SetTheory_subset_dropTo >>
     simp [CL_SetTheory_strictU_dropClosed] >>
     conj_tac >-
       (fs [CL_SetTheory_Subset_def, CL_SetTheory_mem_sep, CL_SetTheory_TupleLe_def,
            CL_SetTheory_FamLe_def] >> metis_tac []) >>
     conj_tac >-
       metis_tac [CL_SetTheory_famSpace_app, CL_SetTheory_InTupleSpace_def] >>
     qexists_tac `CL_SetTheory_app L (CL_SetTheory_lfpTuple L w k Is Phi m') i'` >>
     simp [CL_SetTheory_sep_subset] >>
     metis_tac [CL_SetTheory_famSpace_app, CL_SetTheory_InTupleSpace_def]) >>
  `CL_SetTheory_TupleLe L k Is (CL_SetTheory_lfpTuple L w k Is Phi)
      (CL_SetTheory_sepTuple L w k Is Phi P)` by metis_tac [CL_SetTheory_lfpTuple_le] >>
  `L.Mem x (CL_SetTheory_app L (CL_SetTheory_sepTuple L w k Is Phi P m) i)` by
    (fs [CL_SetTheory_TupleLe_def, CL_SetTheory_FamLe_def, CL_SetTheory_Subset_def] >>
     metis_tac []) >>
  metis_tac [CL_SetTheory_mem_app_sepTuple_imp]
QED

(* Lean: ConLeche.SetTheory.isClosedTuple_congr  SetTheory_Derive_LfpTuple.lean:230 *)
Theorem CL_SetTheory_isClosedTuple_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Is':num -> 'V) (Phi:(num -> 'V) -> num -> 'V) (Phi':(num -> 'V) -> num -> 'V).
       (!(m:num). m < k ==> Is m = Is' m) ==>
       (!(X:num -> 'V). CL_SetTheory_InTupleSpace L w k Is X ==> (!(m:num). m < k ==> Phi X m = Phi' X m)) ==>
       (!(X:num -> 'V).
          CL_SetTheory_IsClosedTuple L w k Is Phi X <=> CL_SetTheory_IsClosedTuple L w k Is' Phi' X))
Proof
  rpt strip_tac >>
  simp [CL_SetTheory_IsClosedTuple_def, CL_SetTheory_InTupleSpace_def,
        CL_SetTheory_TupleLe_def] >>
  eq_tac >> strip_tac
  >- (`CL_SetTheory_InTupleSpace L w k Is X` by simp [CL_SetTheory_InTupleSpace_def] >>
      conj_tac >> rpt strip_tac >> metis_tac [])
  >- (`CL_SetTheory_InTupleSpace L w k Is X` by
        (rw [CL_SetTheory_InTupleSpace_def] >> metis_tac []) >>
      conj_tac >> rpt strip_tac >> metis_tac [])
QED

(* Lean: ConLeche.SetTheory.lfpTuple_congr  SetTheory_Derive_LfpTuple.lean:247 *)
Theorem CL_SetTheory_lfpTuple_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Is':num -> 'V) (Phi:(num -> 'V) -> num -> 'V) (Phi':(num -> 'V) -> num -> 'V).
       (!(m:num). m < k ==> Is m = Is' m) ==>
       (!(X:num -> 'V). CL_SetTheory_InTupleSpace L w k Is X ==> (!(m:num). m < k ==> Phi X m = Phi' X m)) ==>
       (!(m:num). m < k ==> CL_SetTheory_lfpTuple L w k Is Phi m = CL_SetTheory_lfpTuple L w k Is' Phi' m))
Proof
  rpt strip_tac >>
  `CL_SetTheory_IsClosedTuple L w k Is Phi =
   CL_SetTheory_IsClosedTuple L w k Is' Phi'` by
    (simp [FUN_EQ_THM] >> metis_tac [CL_SetTheory_isClosedTuple_congr]) >>
  simp [CL_SetTheory_lfpTuple_def]
QED
