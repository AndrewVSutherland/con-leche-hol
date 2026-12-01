Theory CL3_SetTheory_Derive_LfpFam_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_SetTheory_Derive_Empty_1 CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Pt CL_SetTheory_Derive_Pt_1
  CL_SetTheory_Core_1 CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Tg
  CL_SetTheory_Derive_Universe_1 CL_SetTheory_Derive_Tg_1 CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_Univ CL3_SetTheory_Derive_TypeU_1
  CL3_SetTheory_Derive_TypeU_2 CL3_SetTheory_Core_1 CL3_SetTheory_Derive_Univ_1 CL3_SetTheory_Derive_LfpFam_1
  CL3_SetTheory_Derive_LfpFam_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.strictU_dropClosed  SetTheory_Derive_LfpFam.lean:299 *)
Theorem CL_SetTheory_strictU_dropClosed:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(w:num). CL_SetTheory_DropClosed L (CL_SetTheory_strictU L w))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  Cases_on `w = 0`
  >- (gvs [CL_SetTheory_DropClosed_def, CL_SetTheory_strictU_zero,
           CL_SetTheory_mem_univZero] >>
      metis_tac [CL_SetTheory_Subset_trans]) >>
  REWRITE_TAC [CL_SetTheory_DropClosed_def] >>
  rpt gen_tac >> rpt disch_tac >>
  drule_then (qspec_then `w` mp_tac) CL_SetTheory_mem_strictU_pos >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_tac >> fs [CL_SetTheory_Strict_def] >>
  `L.Mem SS (CL_SetTheory_tg L w)` by
    metis_tac [CL_SetTheory_subsetClosed_tg, CL_SetTheory_SubsetClosed_def] >>
  `SS = CL_SetTheory_pt L` by metis_tac [CL_SetTheory_Subset_def] >>
  gvs [] >>
  irule CL_SetTheory_Subset_antisymm >>
  qexists_tac `L` >>
  simp [CL_SetTheory_Subset_def, CL_SetTheory_not_mem_empty] >>
  metis_tac [CL_SetTheory_eq_pt_of_subset_pt]
QED

Theorem lfpFam_strict_famUnion_membership[local]:
  CL_SetTheory L ==>
  (L.Mem x (L.sUnion (L.image FF A)) <=> ?a. L.Mem a A /\ L.Mem x (FF a))
Proof
  rw [CL_SetTheory_def] >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.strictU_famUnion_mem  SetTheory_Derive_LfpFam.lean:316 *)
Theorem CL_SetTheory_strictU_famUnion_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(A:'V) (FF:'V -> 'V).
          L.Mem A (CL_SetTheory_tg L w) ==>
          (!(a:'V). L.Mem a A ==> L.Mem (FF a) (CL_SetTheory_strictU L w)) ==>
          L.Mem (L.sUnion (L.image FF A)) (CL_SetTheory_strictU L w)))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  rpt gen_tac >> rpt disch_tac >>
  drule_then (qspec_then `w` mp_tac) CL_SetTheory_mem_strictU_pos >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_tac >> fs [CL_SetTheory_Strict_def] >>
  rpt strip_tac
  >- (irule CL_IsTGUniverse_famUnion_mem >>
      metis_tac [CL_SetTheory_tg_isTGUniverse])
  >- (`?a. L.Mem a A /\ L.Mem (CL_SetTheory_ptTag L) (FF a)` by
        metis_tac [CL_SetTheory_ptTag_mem_pt, lfpFam_strict_famUnion_membership] >>
      `CL_SetTheory_Subset L (FF a) (CL_SetTheory_pt L)` by
        metis_tac [CL_SetTheory_Subset_def, lfpFam_strict_famUnion_membership] >>
      metis_tac [CL_SetTheory_eq_pt_of_subset_pt])
  >- metis_tac [lfpFam_strict_famUnion_membership]
QED

(* Lean: ConLeche.SetTheory.famSpace_app  SetTheory_Derive_LfpFam.lean:337 *)
Theorem CL_SetTheory_famSpace_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (II:'V) (X:'V) (i:'V).
       L.Mem X (CL_SetTheory_famSpace L w II) ==>
       L.Mem i II ==>
       L.Mem (CL_SetTheory_app L X i) (CL_SetTheory_strictU L w))
Proof
  simp [CL_SetTheory_famSpace_def] >>
  metis_tac [CL_SetTheory_famSpaceIn_app]
QED

(* Lean: ConLeche.SetTheory.famSpace_subset_univ  SetTheory_Derive_LfpFam.lean:341 *)
Theorem CL_SetTheory_famSpace_subset_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (II:'V).
       CL_SetTheory_Subset L (CL_SetTheory_famSpace L w II)
         (CL_SetTheory_famSpaceIn L (CL_SetTheory_univ L w) II))
Proof
  simp [CL_SetTheory_famSpace_def] >>
  metis_tac [CL_SetTheory_famSpaceIn_mono, CL_SetTheory_strictU_subset_univ]
QED

(* Lean: ConLeche.SetTheory.famSpace_app_univ  SetTheory_Derive_LfpFam.lean:345 *)
Theorem CL_SetTheory_famSpace_app_univ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (II:'V) (X:'V) (i:'V).
       L.Mem X (CL_SetTheory_famSpace L w II) ==>
       L.Mem i II ==>
       L.Mem (CL_SetTheory_app L X i) (CL_SetTheory_univ L w))
Proof
  metis_tac [CL_SetTheory_famSpace_app, CL_SetTheory_mem_univ_of_mem_strictU]
QED

(* Lean: ConLeche.SetTheory.famSpace_ext  SetTheory_Derive_LfpFam.lean:350 *)
Theorem CL_SetTheory_famSpace_ext:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (II:'V) (X:'V) (Y:'V).
       L.Mem X (CL_SetTheory_famSpace L w II) ==>
       L.Mem Y (CL_SetTheory_famSpace L w II) ==>
       (!(i:'V). L.Mem i II ==> CL_SetTheory_app L X i = CL_SetTheory_app L Y i) ==>
       X = Y)
Proof
  simp [CL_SetTheory_famSpace_def] >>
  metis_tac [CL_SetTheory_famSpaceIn_ext]
QED

(* Lean: ConLeche.SetTheory.famOf_mem_famSpace  SetTheory_Derive_LfpFam.lean:355 *)
Theorem CL_SetTheory_famOf_mem_famSpace:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (II:'V) (G:'V -> 'V).
       (!(i:'V). L.Mem i II ==> L.Mem (G i) (CL_SetTheory_strictU L w)) ==>
       L.Mem (CL_SetTheory_famOf L G II) (CL_SetTheory_famSpace L w II))
Proof
  simp [CL_SetTheory_famSpace_def] >>
  metis_tac [CL_SetTheory_famOf_mem_famSpaceIn]
QED

(* Lean: ConLeche.SetTheory.lfpFamSet_mem  SetTheory_Derive_LfpFam.lean:364 *)
Theorem CL_SetTheory_lfpFamSet_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (II:'V) (FF:'V). L.Mem (CL_SetTheory_lfpFamSet L w II FF) (CL_SetTheory_famSpace L w II))
Proof
  simp [CL_SetTheory_lfpFamSet_def, CL_SetTheory_famSpace_def] >>
  metis_tac [CL_SetTheory_lfpFamIn_mem, CL_SetTheory_empty_mem_strictU]
QED
