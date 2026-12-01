Theory CL3_SetModel_Access_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Core CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_Graphs
  CL_SetTheory_Derive_Sep_1 CL_SetTheory_Core_1 CLT_SetTheory_Derive_Sep CL3_SetTheory_Derive_LfpFam_1
  CL3_SetTheory_Derive_LfpFam_2 CL3_SetTheory_Derive_LfpFam_3 CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_SetTheory_Core_1 CL3_SetModel_Access_1 CL3_SetModel_Access_3
  CL3_SetModel_Access_5 CL3_SetModel_Access_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.mixT  SetModel_Access.lean:702 *)
Definition CL_SetTheory_mixT_def:
  (CL_SetTheory_mixT : (num -> bool) -> (num -> 'V) -> (num -> 'V) -> num -> 'V) (G:num -> bool)
    (CC:num -> 'V)
    (Y:num -> 'V)
    (c:num) =
    if G c then Y c else CC c
End

(* Lean: ConLeche.SetTheory.mixT_self  SetModel_Access.lean:709 *)
Theorem CL_SetTheory_mixT_self:
  !(G:num -> bool) (CC:num -> 'V). CL_SetTheory_mixT G CC CC = CC
Proof
  simp [FUN_EQ_THM, CL_SetTheory_mixT_def]
QED

(* Lean: ConLeche.SetTheory.mixT_mem  SetModel_Access.lean:712 *)
Theorem CL_SetTheory_mixT_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (G:num -> bool) (CC:num -> 'V) (Y:num -> 'V).
       CL_SetTheory_InTupleSpace L w k Is CC ==>
       CL_SetTheory_InTupleSpace L w k Is Y ==>
       CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_mixT G CC Y))
Proof
  rw [CL_SetTheory_InTupleSpace_def, CL_SetTheory_mixT_def] >>
  IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.SetTheory.mixT_le  SetModel_Access.lean:718 *)
Theorem CL_SetTheory_mixT_le:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (Is:num -> 'V) (G:num -> bool) (CC:num -> 'V) (Y:num -> 'V) (Y':num -> 'V).
       CL_SetTheory_TupleLe L k Is Y Y' ==>
       CL_SetTheory_TupleLe L k Is (CL_SetTheory_mixT G CC Y) (CL_SetTheory_mixT G CC Y'))
Proof
  rw [CL_SetTheory_TupleLe_def, CL_SetTheory_mixT_def] >>
  IF_CASES_TAC >> metis_tac [CL_SetTheory_FamLe_refl]
QED

(* Lean: ConLeche.SetTheory.mixT_monoTuple  SetModel_Access.lean:724 *)
Theorem CL_SetTheory_mixT_monoTuple:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V) (G:num -> bool).
       CL_SetTheory_MonoTuple L w k Is Phi ==>
       (!(CC:num -> 'V).
          CL_SetTheory_InTupleSpace L w k Is CC ==>
          CL_SetTheory_MonoTuple L w k Is (\(Y:num -> 'V). Phi (CL_SetTheory_mixT G CC Y))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_SetTheory_MonoTuple _ _ _ _ _`
    (assume_tac o REWRITE_RULE [CL_SetTheory_MonoTuple_def]) >>
  simp [CL_SetTheory_MonoTuple_def] >>
  map_every qx_gen_tac [`X`, `Y`] >> rpt disch_tac >>
  `CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_mixT G CC X)` by
    metis_tac [CL_SetTheory_mixT_mem] >>
  `CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_mixT G CC Y)` by
    metis_tac [CL_SetTheory_mixT_mem] >>
  `CL_SetTheory_TupleLe L k Is (CL_SetTheory_mixT G CC X)
     (CL_SetTheory_mixT G CC Y)` by metis_tac [CL_SetTheory_mixT_le] >>
  metis_tac []
QED

(* Lean: ConLeche.SetTheory.mixT_mapsTuple  SetModel_Access.lean:729 *)
Theorem CL_SetTheory_mixT_mapsTuple:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V) (G:num -> bool).
       CL_SetTheory_MapsTuple L w k Is Phi ==>
       (!(CC:num -> 'V).
          CL_SetTheory_InTupleSpace L w k Is CC ==>
          CL_SetTheory_MapsTuple L w k Is (\(Y:num -> 'V). Phi (CL_SetTheory_mixT G CC Y))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_SetTheory_MapsTuple _ _ _ _ _`
    (assume_tac o REWRITE_RULE [CL_SetTheory_MapsTuple_def]) >>
  simp [CL_SetTheory_MapsTuple_def] >> qx_gen_tac `X` >> disch_tac >>
  `CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_mixT G CC X)` by
    metis_tac [CL_SetTheory_mixT_mem] >>
  metis_tac []
QED

(* Lean: ConLeche.SetTheory.accTuple_mixT  SetModel_Access.lean:734 *)
Theorem CL_SetTheory_accTuple_mixT:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V) (G:num -> bool) (A:'V).
       CL_SetTheory_AccTuple L w k Is k Is Phi A ==>
       (!(CC:num -> 'V).
          CL_SetTheory_InTupleSpace L w k Is CC ==>
          CL_SetTheory_AccTuple L w k Is k Is (\(Y:num -> 'V). Phi (CL_SetTheory_mixT G CC Y)) A))
Proof
  rpt strip_tac >>
  simp [CL_SetTheory_AccTuple_def] >>
  map_every qx_gen_tac [`Y`] >> disch_tac >>
  qx_gen_tac `m` >> disch_tac >> qx_gen_tac `i` >> disch_tac >>
  qx_gen_tac `x` >> disch_tac >>
  `CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_mixT G CC Y)` by
    metis_tac [CL_SetTheory_mixT_mem] >>
  qpat_x_assum `CL_SetTheory_AccTuple _ _ _ _ _ _ _ _`
    (mp_tac o Q.SPEC `CL_SetTheory_mixT G CC Y` o
     REWRITE_RULE [CL_SetTheory_AccTuple_def]) >>
  simp [] >> disch_then (qspec_then `m` mp_tac) >>
  simp [] >> disch_then (qspec_then `i` mp_tac) >>
  simp [] >> disch_then (qspec_then `x` mp_tac) >> simp [] >>
  strip_tac >>
  qexistsl_tac [`CL_SetTheory_sep L B (\a. G (FST (g a)))`, `g`] >>
  conj_tac
  >- (`CL_SetTheory_Subset L (CL_SetTheory_sep L B (\a. G (FST (g a)))) B` by
        (irule CL_SetTheory_sep_subset >> simp []) >>
      metis_tac [CL_SetTheory_Subset_trans]) >>
  simp [CL_SetTheory_mem_sep] >> conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!a. L.Mem a B ==> CL_SetTheory_InTup _ _ _ _ _`
        (qspec_then `a` mp_tac) >>
      simp [CL_SetTheory_InTup_def, CL_SetTheory_mixT_def]) >>
  qx_gen_tac `Y'` >> rpt disch_tac >>
  `CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_mixT G CC Y')` by
    metis_tac [CL_SetTheory_mixT_mem] >>
  qpat_x_assum `!X'. CL_SetTheory_InTupleSpace _ _ _ _ X' ==> _`
    (qspec_then `CL_SetTheory_mixT G CC Y'` irule) >>
  simp [] >>
  qx_gen_tac `a` >> disch_tac >> Cases_on `G (FST (g a))`
  >- (qpat_x_assum `!a. L.Mem a B /\ _ ==> _` (qspec_then `a` mp_tac) >>
      simp [CL_SetTheory_InTup_def, CL_SetTheory_mixT_def]) >>
  qpat_x_assum `!a. L.Mem a B ==> CL_SetTheory_InTup _ _ _ _ _`
    (qspec_then `a` mp_tac) >>
  simp [CL_SetTheory_InTup_def, CL_SetTheory_mixT_def]
QED

(* Lean: ConLeche.SetTheory.mixT_isClosed  SetModel_Access.lean:758 *)
Theorem CL_SetTheory_mixT_isClosed:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V) (G:num -> bool).
       (?(L1:num -> 'V). CL_SetTheory_IsClosedTuple L w k Is Phi L1) ==>
       CL_SetTheory_MonoTuple L w k Is Phi ==>
       CL_SetTheory_MapsTuple L w k Is Phi ==>
       CL_SetTheory_IsClosedTuple L w k Is
         (\(Y:num -> 'V). Phi (CL_SetTheory_mixT G (CL_SetTheory_lfpTuple L w k Is Phi) Y))
         (CL_SetTheory_lfpTuple L w k Is Phi))
Proof
  rpt strip_tac >>
  simp [CL_SetTheory_IsClosedTuple_def, CL_SetTheory_mixT_self] >>
  metis_tac [CL_SetTheory_lfpTuple_mem, CL_SetTheory_lfpTuple_closed]
QED

(* Lean: ConLeche.SetTheory.lfpTuple_mixT  SetModel_Access.lean:767 *)
Theorem CL_SetTheory_lfpTuple_mixT:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V) (G:num -> bool).
       (?(L1:num -> 'V). CL_SetTheory_IsClosedTuple L w k Is Phi L1) ==>
       CL_SetTheory_MonoTuple L w k Is Phi ==>
       CL_SetTheory_MapsTuple L w k Is Phi ==>
       (!(m:num).
          m < k ==>
          G m ==>
          CL_SetTheory_lfpTuple L w k Is
            (\(Y:num -> 'V). Phi (CL_SetTheory_mixT G (CL_SetTheory_lfpTuple L w k Is Phi) Y))
            m =
            CL_SetTheory_lfpTuple L w k Is Phi m))
Proof
  rpt strip_tac >>
  `CL_SetTheory_IsClosedTuple L w k Is
    (\Y. Phi (CL_SetTheory_mixT G (CL_SetTheory_lfpTuple L w k Is Phi) Y))
    (CL_SetTheory_lfpTuple L w k Is Phi)` by
    metis_tac [CL_SetTheory_mixT_isClosed] >>
  `CL_SetTheory_TupleLe L k Is (Phi (CL_SetTheory_lfpTuple L w k Is Phi))
    (CL_SetTheory_lfpTuple L w k Is Phi)` by
    metis_tac [CL_SetTheory_lfpTuple_closed] >>
  `CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_lfpTuple L w k Is Phi)` by
    metis_tac [CL_SetTheory_lfpTuple_mem] >>
  qabbrev_tac `CC = CL_SetTheory_lfpTuple L w k Is Phi` >>
  `CL_SetTheory_MonoTuple L w k Is (\Y. Phi (CL_SetTheory_mixT G CC Y))` by
    metis_tac [CL_SetTheory_mixT_monoTuple] >>
  `CL_SetTheory_MapsTuple L w k Is (\Y. Phi (CL_SetTheory_mixT G CC Y))` by
    metis_tac [CL_SetTheory_mixT_mapsTuple] >>
  qabbrev_tac `Theta = \Y. Phi (CL_SetTheory_mixT G CC Y)` >>
  `CL_SetTheory_TupleLe L k Is (Theta (CL_SetTheory_lfpTuple L w k Is Theta))
    (CL_SetTheory_lfpTuple L w k Is Theta)` by
    metis_tac [CL_SetTheory_lfpTuple_closed] >>
  `CL_SetTheory_TupleLe L k Is (CL_SetTheory_lfpTuple L w k Is Theta) CC` by
    metis_tac [CL_SetTheory_lfpTuple_le] >>
  `CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_lfpTuple L w k Is Theta)` by
    metis_tac [CL_SetTheory_lfpTuple_mem] >>
  qabbrev_tac `DD = CL_SetTheory_lfpTuple L w k Is Theta` >>
  `CL_SetTheory_InTupleSpace L w k Is (CL_SetTheory_mixT G CC DD)` by
    metis_tac [CL_SetTheory_mixT_mem] >>
  `CL_SetTheory_TupleLe L k Is (CL_SetTheory_mixT G CC DD) CC` by
    metis_tac [CL_SetTheory_mixT_le, CL_SetTheory_mixT_self] >>
  `CL_SetTheory_TupleLe L k Is (Phi (CL_SetTheory_mixT G CC DD)) (Phi CC)` by
    metis_tac [CL_SetTheory_MonoTuple_def] >>
  `CL_SetTheory_IsClosedTuple L w k Is Phi (CL_SetTheory_mixT G CC DD)` by
    (simp [CL_SetTheory_IsClosedTuple_def] >>
     qunabbrev_tac `Theta` >>
     fs [CL_SetTheory_TupleLe_def] >>
     qx_gen_tac `c` >> disch_tac >>
     Cases_on `G c` >> simp [CL_SetTheory_mixT_def] >>
     metis_tac [CL_SetTheory_FamLe_trans]) >>
  `CL_SetTheory_TupleLe L k Is CC (CL_SetTheory_mixT G CC DD)` by
    (qunabbrev_tac `CC` >> metis_tac [CL_SetTheory_lfpTuple_le]) >>
  `CL_SetTheory_mixT G CC DD m = DD m` by simp [CL_SetTheory_mixT_def] >>
  fs [CL_SetTheory_InTupleSpace_def, CL_SetTheory_TupleLe_def] >>
  `CL_SetTheory_FamLe L (Is m) (DD m) (CC m) /\
   CL_SetTheory_FamLe L (Is m) (CC m) (DD m)` by metis_tac [] >>
  drule_then (qspecl_then [`w`, `Is m`, `DD m`, `CC m`] irule)
    CL_SetTheory_famSpace_ext >>
  fs [CL_SetTheory_FamLe_def] >> metis_tac [CL_SetTheory_Subset_antisymm]
QED
