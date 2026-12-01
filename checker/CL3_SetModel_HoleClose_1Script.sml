Theory CL3_SetModel_HoleClose_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Core CLT_SetTheory_Derive_LfpFam
  CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.lfpTuple_le_on  SetModel_HoleClose.lean:40 *)
Theorem CL_SetTheory_lfpTuple_le_on:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Phi:(num -> 'V) -> num -> 'V).
       (?(L1:num -> 'V). CL_SetTheory_IsClosedTuple L w k Is Phi L1) ==>
       CL_SetTheory_MonoTuple L w k Is Phi ==>
       CL_SetTheory_MapsTuple L w k Is Phi ==>
       (!(G:num -> bool) (B:num -> 'V).
          CL_SetTheory_InTupleSpace L w k Is B ==>
          (!(g:num).
             g < k ==>
             G g ==>
             CL_SetTheory_FamLe L (Is g)
               (Phi (\(x:num). if G x then B x else CL_SetTheory_lfpTuple L w k Is Phi x) g)
               (B g)) ==>
          (!(g:num).
             g < k ==> G g ==> CL_SetTheory_FamLe L (Is g) (CL_SetTheory_lfpTuple L w k Is Phi g) (B g))))
Proof
  rpt gen_tac >> disch_tac >>
  rpt gen_tac >> rpt disch_tac >>
  rpt gen_tac >> rpt disch_tac >>
  qabbrev_tac `Z = \m. if G m then B m else CL_SetTheory_lfpTuple L w k Is Phi m` >>
  qabbrev_tac `PP = \m i x. G m ==> L.Mem x (CL_SetTheory_app L (B m) i)` >>
  qabbrev_tac `SS = CL_SetTheory_sepTuple L w k Is Phi PP` >>
  `CL_SetTheory_InTupleSpace L w k Is Z` by
    (drule_then (qspecl_then [`w`,`k`,`Is`,`Phi`] mp_tac) CL_SetTheory_lfpTuple_mem >>
     simp [CL_SetTheory_InTupleSpace_def] >> strip_tac >>
     fs [CL_SetTheory_InTupleSpace_def] >> rw [Abbr `Z`]) >>
  `CL_SetTheory_InTupleSpace L w k Is SS` by
    simp [Abbr `SS`, CL_SetTheory_sepTuple_mem] >>
  `CL_SetTheory_TupleLe L k Is SS Z` by
    (rw [CL_SetTheory_TupleLe_def, CL_SetTheory_FamLe_def, CL_SetTheory_Subset_def] >>
     drule_then (qspecl_then [`w`,`k`,`Is`,`Phi`,`PP`,`m`,`i`,`z`] mp_tac)
       CL_SetTheory_mem_app_sepTuple_imp >>
     fs [Abbr `SS`, Abbr `PP`, Abbr `Z`] >> rw [] >> fs []) >>
  `CL_SetTheory_TupleLe L k Is (Phi SS) (Phi Z)` by
    (fs [CL_SetTheory_MonoTuple_def] >> metis_tac []) >>
  drule_then (qspecl_then [`w`,`k`,`Is`,`Phi`] mp_tac) CL_SetTheory_lfpTuple_induction >>
  disch_then (qspec_then `PP` mp_tac) >>
  fs [Abbr `SS`, Abbr `Z`, Abbr `PP`, CL_SetTheory_TupleLe_def,
      CL_SetTheory_FamLe_def, CL_SetTheory_Subset_def] >>
  metis_tac []
QED
