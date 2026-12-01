Theory CL3_SetTheory_Derive_LfpFam_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core CLT_SetTheory_Derive_LfpFam CL_SetTheory_Derive_Graphs_2
  CLT_SetTheory_Derive_Pt CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Sep_1 CLT_SetTheory_Derive_Empty
  CLT_SetTheory_Derive_Sep CL_SetTheory_Core_1 CLT_SetTheory_Derive_Tg CL3_SetTheory_Core_1
  CL3_SetTheory_Derive_Lfp_1 CL3_SetTheory_Derive_LfpFam_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.MonoFamIn  SetTheory_Derive_LfpFam.lean:161 *)
Definition CL_SetTheory_MonoFamIn_def:
  (CL_SetTheory_MonoFamIn : 'V CL_SetTheory_ops -> 'V -> 'V -> 'V -> bool) (L:'V CL_SetTheory_ops) (CC:'V)
    (II:'V)
    (FF:'V) <=>
    !(X:'V) (Y:'V).
      L.Mem X (CL_SetTheory_famSpaceIn L CC II) ==>
      L.Mem Y (CL_SetTheory_famSpaceIn L CC II) ==>
      CL_SetTheory_FamLe L II X Y ==>
      CL_SetTheory_FamLe L II (CL_SetTheory_app L FF X) (CL_SetTheory_app L FF Y)
End

(* Lean: ConLeche.SetTheory.MapsFamIn  SetTheory_Derive_LfpFam.lean:165 *)
Definition CL_SetTheory_MapsFamIn_def:
  (CL_SetTheory_MapsFamIn : 'V CL_SetTheory_ops -> 'V -> 'V -> 'V -> bool) (L:'V CL_SetTheory_ops) (CC:'V)
    (II:'V)
    (FF:'V) <=>
    !(X:'V).
      L.Mem X (CL_SetTheory_famSpaceIn L CC II) ==>
      L.Mem (CL_SetTheory_app L FF X) (CL_SetTheory_famSpaceIn L CC II)
End

(* Lean: ConLeche.SetTheory.famSpaceIn_app  SetTheory_Derive_LfpFam.lean:169 *)
Theorem CL_SetTheory_famSpaceIn_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:'V) (II:'V) (X:'V) (i:'V).
       L.Mem X (CL_SetTheory_famSpaceIn L CC II) ==> L.Mem i II ==> L.Mem (CL_SetTheory_app L X i) CC)
Proof
  rpt strip_tac >>
  qpat_x_assum `L.Mem X (CL_SetTheory_famSpaceIn L CC II)` mp_tac >>
  simp [CL_SetTheory_famSpaceIn_def] >> IF_CASES_TAC >>
  first_assum (fn h => mp_tac (Q.SPECL [`II`,`X`,`i`,`\x. CC`]
    (MATCH_MP CL_SetTheory_app_mem_of_mem_piSet h))) >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.famOf_app_eq  SetTheory_Derive_LfpFam.lean:173 *)
Theorem CL_SetTheory_famOf_app_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:'V) (II:'V) (X:'V).
       L.Mem X (CL_SetTheory_famSpaceIn L CC II) ==>
       CL_SetTheory_famOf L (\(i:'V). CL_SetTheory_app L X i) II = X)
Proof
  rpt strip_tac >>
  qpat_x_assum `L.Mem X (CL_SetTheory_famSpaceIn L CC II)` mp_tac >>
  simp [CL_SetTheory_famSpaceIn_def, CL_SetTheory_famOf_def] >> IF_CASES_TAC
  >- (first_assum (fn h => mp_tac (Q.SPECL [`II`,`X`,`\x. CC`]
        (MATCH_MP CL_SetTheory_eq_graph_app_of_mem_piSet h))) >> simp []) >>
  simp [CL_SetTheory_mem_unitSet_iff] >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.famSpaceIn_ext  SetTheory_Derive_LfpFam.lean:183 *)
Theorem CL_SetTheory_famSpaceIn_ext:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:'V) (II:'V) (X:'V) (Y:'V).
       L.Mem X (CL_SetTheory_famSpaceIn L CC II) ==>
       L.Mem Y (CL_SetTheory_famSpaceIn L CC II) ==>
       (!(i:'V). L.Mem i II ==> CL_SetTheory_app L X i = CL_SetTheory_app L Y i) ==>
       X = Y)
Proof
  rpt strip_tac >>
  `CL_SetTheory_famOf L (\i. CL_SetTheory_app L X i) II = X`
    by metis_tac [CL_SetTheory_famOf_app_eq] >>
  `CL_SetTheory_famOf L (\i. CL_SetTheory_app L Y i) II = Y`
    by metis_tac [CL_SetTheory_famOf_app_eq] >>
  `CL_SetTheory_famOf L (\i. CL_SetTheory_app L X i) II =
   CL_SetTheory_famOf L (\i. CL_SetTheory_app L Y i) II` by
    (first_assum (fn h => mp_tac (Q.SPECL [`\i. CL_SetTheory_app L X i`,
       `\i. CL_SetTheory_app L Y i`, `II`] (MATCH_MP CL_SetTheory_famOf_congr h))) >>
     simp []) >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.famOf_mem_famSpaceIn  SetTheory_Derive_LfpFam.lean:189 *)
Theorem CL_SetTheory_famOf_mem_famSpaceIn:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:'V) (II:'V) (G:'V -> 'V).
       (!(i:'V). L.Mem i II ==> L.Mem (G i) CC) ==>
       L.Mem (CL_SetTheory_famOf L G II) (CL_SetTheory_famSpaceIn L CC II))
Proof
  rpt strip_tac >> simp [CL_SetTheory_famOf_def, CL_SetTheory_famSpaceIn_def] >>
  IF_CASES_TAC
  >- (first_assum (fn h => mp_tac (Q.SPECL [`II`,`\i. CC`,`G`]
        (MATCH_MP CL_SetTheory_graph_mem_piSet h))) >> simp []) >>
  simp [CL_SetTheory_mem_unitSet_iff]
QED

(* Lean: ConLeche.SetTheory.famSpaceIn_mono  SetTheory_Derive_LfpFam.lean:198 *)
Theorem CL_SetTheory_famSpaceIn_mono:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:'V) (D:'V) (II:'V).
       CL_SetTheory_Subset L CC D ==>
       CL_SetTheory_Subset L (CL_SetTheory_famSpaceIn L CC II) (CL_SetTheory_famSpaceIn L D II))
Proof
  rw [CL_SetTheory_Subset_def] >>
  `CL_SetTheory_famOf L (\i. CL_SetTheory_app L z i) II = z`
    by metis_tac [CL_SetTheory_famOf_app_eq] >>
  pop_assum (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
  first_assum (fn h => mp_tac (Q.SPECL [`D`,`II`,`\i. CL_SetTheory_app L z i`] (MATCH_MP CL_SetTheory_famOf_mem_famSpaceIn h))) >>
  simp [] >> metis_tac [CL_SetTheory_famSpaceIn_app]
QED

(* Lean: ConLeche.SetTheory.forall_of_mem_app_lfpFamIn  SetTheory_Derive_LfpFam.lean:217 *)
Theorem CL_SetTheory_forall_of_mem_app_lfpFamIn:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:'V) (II:'V) (FF:'V).
       (?(L1:'V). CL_SetTheory_IsClosedFamIn L CC II FF L1) ==>
       (!(i:'V) (x:'V).
          L.Mem i II ==>
          L.Mem x (CL_SetTheory_app L (CL_SetTheory_lfpFamIn L CC II FF) i) ==>
          (!(X:'V). CL_SetTheory_IsClosedFamIn L CC II FF X ==> L.Mem x (CL_SetTheory_app L X i))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> disch_tac >> rpt strip_tac >>
  qpat_x_assum `L.Mem x (CL_SetTheory_app L (CL_SetTheory_lfpFamIn L CC II FF) i)` mp_tac >>
  simp [CL_SetTheory_lfpFamIn_def, CL_SetTheory_app_famOf] >>
  strip_tac >> drule_all CL_SetTheory_mem_of_mem_dropTo >>
  simp [CL_SetTheory_mem_sep] >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.subset_app_lfpFamIn  SetTheory_Derive_LfpFam.lean:223 *)
Theorem CL_SetTheory_subset_app_lfpFamIn:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:'V) (II:'V) (FF:'V).
       CL_SetTheory_DropClosed L CC ==>
       (?(L1:'V). CL_SetTheory_IsClosedFamIn L CC II FF L1) ==>
       (!(i:'V) (Y:'V).
          L.Mem i II ==>
          L.Mem Y CC ==>
          (!(X:'V).
             CL_SetTheory_IsClosedFamIn L CC II FF X ==> CL_SetTheory_Subset L Y (CL_SetTheory_app L X i)) ==>
          CL_SetTheory_Subset L Y (CL_SetTheory_app L (CL_SetTheory_lfpFamIn L CC II FF) i)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> disch_tac >> rpt strip_tac >>
  qpat_x_assum `?v. CL_SetTheory_IsClosedFamIn L CC II FF v`
    (fn th => assume_tac (SELECT_RULE th) >> assume_tac th) >>
  simp [CL_SetTheory_lfpFamIn_def, CL_SetTheory_app_famOf] >>
  qmatch_goalsub_abbrev_tac `CL_SetTheory_dropTo L CC SS` >>
  qabbrev_tac `chosen = @v. CL_SetTheory_IsClosedFamIn L CC II FF v` >>
  `L.Mem (CL_SetTheory_app L chosen i) CC` by
    (qpat_x_assum `CL_SetTheory_IsClosedFamIn L CC II FF chosen`
       (assume_tac o CONJUNCT1 o REWRITE_RULE [CL_SetTheory_IsClosedFamIn_def]) >>
     first_assum (fn h => mp_tac (Q.SPECL [`CC`,`II`,`chosen`,`i`]
         (MATCH_MP CL_SetTheory_famSpaceIn_app h))) >> simp []) >>
  first_assum (fn h => mp_tac (Q.SPECL [`CC`,`CL_SetTheory_app L chosen i`,`SS`,`Y`]
    (MATCH_MP CL_SetTheory_subset_dropTo h))) >>
  qunabbrev_tac `SS` >> simp [CL_SetTheory_sep_subset] >>
  `CL_SetTheory_Subset L Y (CL_SetTheory_sep L (CL_SetTheory_app L chosen i)
      (\x. !X. CL_SetTheory_IsClosedFamIn L CC II FF X ==> L.Mem x (CL_SetTheory_app L X i)))` by
    (fs [CL_SetTheory_Subset_def, CL_SetTheory_mem_sep] >> metis_tac []) >>
  simp []
QED

(* Lean: ConLeche.SetTheory.lfpFamIn_le  SetTheory_Derive_LfpFam.lean:234 *)
Theorem CL_SetTheory_lfpFamIn_le:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:'V) (II:'V) (FF:'V) (X:'V).
       CL_SetTheory_IsClosedFamIn L CC II FF X ==>
       CL_SetTheory_FamLe L II (CL_SetTheory_lfpFamIn L CC II FF) X)
Proof
  rw [CL_SetTheory_FamLe_def, CL_SetTheory_Subset_def] >>
  metis_tac [CL_SetTheory_forall_of_mem_app_lfpFamIn]
QED

(* Lean: ConLeche.SetTheory.lfpFamIn_mem  SetTheory_Derive_LfpFam.lean:239 *)
Theorem CL_SetTheory_lfpFamIn_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:'V).
       L.Mem (CL_SetTheory_empty L) CC ==>
       (!(II:'V) (FF:'V). L.Mem (CL_SetTheory_lfpFamIn L CC II FF) (CL_SetTheory_famSpaceIn L CC II)))
Proof
  rpt strip_tac >> simp [CL_SetTheory_lfpFamIn_def] >>
  COND_CASES_TAC >> irule CL_SetTheory_famOf_mem_famSpaceIn >>
  simp [CL_SetTheory_dropTo_mem]
QED

(* Lean: ConLeche.SetTheory.lfpFamIn_closed  SetTheory_Derive_LfpFam.lean:247 *)
Theorem CL_SetTheory_lfpFamIn_closed:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:'V) (II:'V) (FF:'V).
       CL_SetTheory_DropClosed L CC ==>
       L.Mem (CL_SetTheory_empty L) CC ==>
       (?(L1:'V). CL_SetTheory_IsClosedFamIn L CC II FF L1) ==>
       CL_SetTheory_MonoFamIn L CC II FF ==>
       CL_SetTheory_MapsFamIn L CC II FF ==>
       CL_SetTheory_FamLe L II (CL_SetTheory_app L FF (CL_SetTheory_lfpFamIn L CC II FF))
         (CL_SetTheory_lfpFamIn L CC II FF))
Proof
  rpt strip_tac >>
  `L.Mem (CL_SetTheory_lfpFamIn L CC II FF) (CL_SetTheory_famSpaceIn L CC II)`
    by metis_tac [CL_SetTheory_lfpFamIn_mem] >>
  fs [CL_SetTheory_FamLe_def, CL_SetTheory_MapsFamIn_def] >> rpt strip_tac >>
  first_assum (fn h => irule (Q.SPECL [`CC`,`II`,`FF`]
    (MATCH_MP CL_SetTheory_subset_app_lfpFamIn h))) >> simp [] >> rpt conj_tac
  >- (rpt strip_tac >>
      `CL_SetTheory_FamLe L II (CL_SetTheory_lfpFamIn L CC II FF) X`
        by metis_tac [CL_SetTheory_lfpFamIn_le] >>
      fs [CL_SetTheory_MonoFamIn_def, CL_SetTheory_IsClosedFamIn_def, CL_SetTheory_FamLe_def] >>
      first_assum (fn h => irule (MATCH_MP (Q.SPECL [`L`,
        `CL_SetTheory_app L (CL_SetTheory_app L FF (CL_SetTheory_lfpFamIn L CC II FF)) i`,
        `CL_SetTheory_app L (CL_SetTheory_app L FF X) i`, `CL_SetTheory_app L X i`]
        CL_SetTheory_Subset_trans) h)) >> metis_tac [])
  >- metis_tac [] >>
  metis_tac [CL_SetTheory_famSpaceIn_app]
QED

(* Lean: ConLeche.SetTheory.lfpFamIn_fixed  SetTheory_Derive_LfpFam.lean:259 *)
Theorem CL_SetTheory_lfpFamIn_fixed:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:'V) (II:'V) (FF:'V).
       CL_SetTheory_DropClosed L CC ==>
       L.Mem (CL_SetTheory_empty L) CC ==>
       (?(L1:'V). CL_SetTheory_IsClosedFamIn L CC II FF L1) ==>
       CL_SetTheory_MonoFamIn L CC II FF ==>
       CL_SetTheory_MapsFamIn L CC II FF ==>
       CL_SetTheory_FamLe L II (CL_SetTheory_lfpFamIn L CC II FF)
         (CL_SetTheory_app L FF (CL_SetTheory_lfpFamIn L CC II FF)))
Proof
  rpt strip_tac >>
  `L.Mem (CL_SetTheory_lfpFamIn L CC II FF) (CL_SetTheory_famSpaceIn L CC II)`
    by metis_tac [CL_SetTheory_lfpFamIn_mem] >>
  `CL_SetTheory_FamLe L II (CL_SetTheory_app L FF (CL_SetTheory_lfpFamIn L CC II FF))
    (CL_SetTheory_lfpFamIn L CC II FF)` by metis_tac [CL_SetTheory_lfpFamIn_closed] >>
  first_assum (fn h => irule (Q.SPECL [`CC`,`II`,`FF`] (MATCH_MP CL_SetTheory_lfpFamIn_le h))) >>
  fs [CL_SetTheory_IsClosedFamIn_def, CL_SetTheory_MapsFamIn_def, CL_SetTheory_MonoFamIn_def] >>
  metis_tac []
QED

(* Lean: ConLeche.SetTheory.app_lfpFamIn_eq  SetTheory_Derive_LfpFam.lean:267 *)
Theorem CL_SetTheory_app_lfpFamIn_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:'V) (II:'V) (FF:'V).
       CL_SetTheory_DropClosed L CC ==>
       L.Mem (CL_SetTheory_empty L) CC ==>
       (?(L1:'V). CL_SetTheory_IsClosedFamIn L CC II FF L1) ==>
       CL_SetTheory_MonoFamIn L CC II FF ==>
       CL_SetTheory_MapsFamIn L CC II FF ==>
       (!(i:'V).
          L.Mem i II ==>
          CL_SetTheory_app L (CL_SetTheory_app L FF (CL_SetTheory_lfpFamIn L CC II FF)) i =
            CL_SetTheory_app L (CL_SetTheory_lfpFamIn L CC II FF) i))
Proof
  rpt strip_tac >>
  `CL_SetTheory_FamLe L II (CL_SetTheory_app L FF (CL_SetTheory_lfpFamIn L CC II FF))
    (CL_SetTheory_lfpFamIn L CC II FF)` by metis_tac [CL_SetTheory_lfpFamIn_closed] >>
  `CL_SetTheory_FamLe L II (CL_SetTheory_lfpFamIn L CC II FF)
    (CL_SetTheory_app L FF (CL_SetTheory_lfpFamIn L CC II FF))`
    by metis_tac [CL_SetTheory_lfpFamIn_fixed] >>
  fs [CL_SetTheory_FamLe_def] >> metis_tac [CL_SetTheory_Subset_antisymm]
QED

(* Lean: ConLeche.SetTheory.subsetClosed_tg  SetTheory_Derive_LfpFam.lean:289 *)
Theorem CL_SetTheory_subsetClosed_tg:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> (!(w:num). CL_SetTheory_SubsetClosed L (CL_SetTheory_tg L w))
Proof
  rw [CL_SetTheory_SubsetClosed_def] >> metis_tac [CL_SetTheory_tg_mem_of_subset_mem]
QED

(* Lean: ConLeche.SetTheory.eq_pt_of_subset_pt  SetTheory_Derive_LfpFam.lean:293 *)
Theorem CL_SetTheory_eq_pt_of_subset_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Y:'V) (y:'V). CL_SetTheory_Subset L Y (CL_SetTheory_pt L) ==> L.Mem y Y ==> Y = CL_SetTheory_pt L)
Proof
  rpt strip_tac >>
  `L.Mem y (CL_SetTheory_pt L)` by metis_tac [CL_SetTheory_Subset_def] >>
  first_assum (fn h => irule (MATCH_MP CL_SetTheory_Subset_antisymm h)) >>
  simp [] >> rw [CL_SetTheory_Subset_def] >> metis_tac [CL_SetTheory_mem_pt]
QED
