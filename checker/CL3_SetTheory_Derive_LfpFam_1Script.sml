Theory CL3_SetTheory_Derive_LfpFam_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_SetTheory_Core_1 CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core CLT_SetTheory_Derive_LfpFam
  CLT_SetTheory_Derive_Empty CL_SetTheory_Derive_Empty_1 CLT_SetTheory_Derive_Pt CL_SetTheory_Derive_Graphs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.FamLe.refl  SetTheory_Derive_LfpFam.lean:62 *)
Theorem CL_SetTheory_FamLe_refl:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> (!(II:'V) (X:'V). CL_SetTheory_FamLe L II X X)
Proof
  simp [CL_SetTheory_FamLe_def, CL_SetTheory_Subset_def]
QED

(* Lean: ConLeche.SetTheory.FamLe.trans  SetTheory_Derive_LfpFam.lean:64 *)
Theorem CL_SetTheory_FamLe_trans:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(II:'V) (X:'V) (Y:'V) (Z:'V).
       CL_SetTheory_FamLe L II X Y ==> CL_SetTheory_FamLe L II Y Z ==> CL_SetTheory_FamLe L II X Z)
Proof
  rw [CL_SetTheory_FamLe_def, CL_SetTheory_Subset_def] >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.SubsetClosed  SetTheory_Derive_LfpFam.lean:69 *)
Definition CL_SetTheory_SubsetClosed_def:
  (CL_SetTheory_SubsetClosed : 'V CL_SetTheory_ops -> 'V -> bool) (L:'V CL_SetTheory_ops) (CC:'V) <=>
    !(y:'V) (z:'V). L.Mem y CC ==> CL_SetTheory_Subset L z y ==> L.Mem z CC
End

(* Lean: ConLeche.SetTheory.DropClosed  SetTheory_Derive_LfpFam.lean:72 *)
Definition CL_SetTheory_DropClosed_def:
  (CL_SetTheory_DropClosed : 'V CL_SetTheory_ops -> 'V -> bool) (L:'V CL_SetTheory_ops) (CC:'V) <=>
    !(Z:'V) (SS:'V) (Y:'V).
      L.Mem Z CC ==>
      CL_SetTheory_Subset L SS Z ==>
      ~L.Mem SS CC ==>
      L.Mem Y CC ==>
      CL_SetTheory_Subset L Y SS ==>
      Y = CL_SetTheory_empty L
End

(* Lean: ConLeche.SetTheory.SubsetClosed.dropClosed  SetTheory_Derive_LfpFam.lean:78 *)
Theorem CL_SetTheory_SubsetClosed_dropClosed:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(CC:'V). CL_SetTheory_SubsetClosed L CC ==> CL_SetTheory_DropClosed L CC)
Proof
  rw [CL_SetTheory_SubsetClosed_def, CL_SetTheory_DropClosed_def] >> metis_tac []
QED

(* Lean: ConLeche.SetTheory.dropTo_of_mem  SetTheory_Derive_LfpFam.lean:85 *)
Theorem CL_SetTheory_dropTo_of_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(CC:'V) (SS:'V). L.Mem SS CC ==> CL_SetTheory_dropTo L CC SS = SS)
Proof
  simp [CL_SetTheory_dropTo_def]
QED

(* Lean: ConLeche.SetTheory.dropTo_mem  SetTheory_Derive_LfpFam.lean:88 *)
Theorem CL_SetTheory_dropTo_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:'V). L.Mem (CL_SetTheory_empty L) CC ==> (!(SS:'V). L.Mem (CL_SetTheory_dropTo L CC SS) CC))
Proof
  rw [CL_SetTheory_dropTo_def] >> rw []
QED

(* Lean: ConLeche.SetTheory.dropTo_subset  SetTheory_Derive_LfpFam.lean:94 *)
Theorem CL_SetTheory_dropTo_subset:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(CC:'V) (SS:'V). CL_SetTheory_Subset L (CL_SetTheory_dropTo L CC SS) SS)
Proof
  rw [CL_SetTheory_dropTo_def] >> Cases_on `L.Mem SS CC` >>
  simp [CL_SetTheory_Subset_refl, CL_SetTheory_empty_subset]
QED

(* Lean: ConLeche.SetTheory.mem_of_mem_dropTo  SetTheory_Derive_LfpFam.lean:100 *)
Theorem CL_SetTheory_mem_of_mem_dropTo:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(CC:'V) (SS:'V) (x:'V). L.Mem x (CL_SetTheory_dropTo L CC SS) ==> L.Mem x SS)
Proof
  metis_tac [CL_SetTheory_dropTo_subset, CL_SetTheory_Subset_def]
QED

(* Lean: ConLeche.SetTheory.subset_dropTo  SetTheory_Derive_LfpFam.lean:102 *)
Theorem CL_SetTheory_subset_dropTo:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:'V) (Z:'V) (SS:'V) (Y:'V).
       CL_SetTheory_DropClosed L CC ==>
       L.Mem Z CC ==>
       CL_SetTheory_Subset L SS Z ==>
       L.Mem Y CC ==>
       CL_SetTheory_Subset L Y SS ==>
       CL_SetTheory_Subset L Y (CL_SetTheory_dropTo L CC SS))
Proof
  rpt strip_tac >> Cases_on `L.Mem SS CC` >>
  fs [CL_SetTheory_dropTo_def] >>
  metis_tac [CL_SetTheory_DropClosed_def, CL_SetTheory_Subset_refl]
QED

(* Lean: ConLeche.SetTheory.famSpaceIn_of_ne  SetTheory_Derive_LfpFam.lean:133 *)
Theorem CL_SetTheory_famSpaceIn_of_ne:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:'V) (II:'V).
       (?(i:'V). L.Mem i II) ==> CL_SetTheory_famSpaceIn L CC II = CL_SetTheory_piSet L II (\(x:'V). CC))
Proof
  simp [CL_SetTheory_famSpaceIn_def]
QED

(* Lean: ConLeche.SetTheory.famSpaceIn_of_empty  SetTheory_Derive_LfpFam.lean:137 *)
Theorem CL_SetTheory_famSpaceIn_of_empty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:'V) (II:'V). ~(?(i:'V). L.Mem i II) ==> CL_SetTheory_famSpaceIn L CC II = CL_SetTheory_unitSet L)
Proof
  simp [CL_SetTheory_famSpaceIn_def]
QED

(* Lean: ConLeche.SetTheory.famOf_of_ne  SetTheory_Derive_LfpFam.lean:140 *)
Theorem CL_SetTheory_famOf_of_ne:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(G:'V -> 'V) (II:'V). (?(i:'V). L.Mem i II) ==> CL_SetTheory_famOf L G II = CL_SetTheory_graph L G II)
Proof
  simp [CL_SetTheory_famOf_def]
QED

(* Lean: ConLeche.SetTheory.famOf_of_empty  SetTheory_Derive_LfpFam.lean:143 *)
Theorem CL_SetTheory_famOf_of_empty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(G:'V -> 'V) (II:'V). ~(?(i:'V). L.Mem i II) ==> CL_SetTheory_famOf L G II = CL_SetTheory_pt L)
Proof
  simp [CL_SetTheory_famOf_def]
QED

(* Lean: ConLeche.SetTheory.app_famOf  SetTheory_Derive_LfpFam.lean:146 *)
Theorem CL_SetTheory_app_famOf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(G:'V -> 'V) (II:'V) (i:'V). L.Mem i II ==> CL_SetTheory_app L (CL_SetTheory_famOf L G II) i = G i)
Proof
  rpt strip_tac >>
  `CL_SetTheory_famOf L G II = CL_SetTheory_graph L G II`
    by metis_tac [CL_SetTheory_famOf_of_ne] >>
  simp [CL_SetTheory_app_graph]
QED

(* Lean: ConLeche.SetTheory.famOf_congr  SetTheory_Derive_LfpFam.lean:150 *)
Theorem CL_SetTheory_famOf_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(G:'V -> 'V) (G':'V -> 'V) (II:'V).
       (!(i:'V). L.Mem i II ==> G i = G' i) ==> CL_SetTheory_famOf L G II = CL_SetTheory_famOf L G' II)
Proof
  rw [CL_SetTheory_famOf_def] >> Cases_on `?j. L.Mem j II` >>
  simp [CL_SetTheory_graph_congr]
QED
