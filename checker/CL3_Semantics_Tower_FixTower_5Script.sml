Theory CL3_Semantics_Tower_FixTower_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Graphs_1 CLT_SetTheory_Core
  CLT_Term_Syntax CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.foldl_app_pt'  Semantics_Tower_FixTower.lean:62 *)
Theorem CL_Semantics_foldl_app_pt':
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ts:'V list). FOLDL (CL_SetTheory_app L) (CL_SetTheory_pt L) ts = CL_SetTheory_pt L)
Proof
  rpt gen_tac >> disch_tac >> Induct >> simp [CL_SetTheory_app_pt]
QED

(* Lean: ConLeche.Semantics.famTyAV  Semantics_Tower_FixTower.lean:68 *)
Definition CL_Semantics_famTyAV_def:
  (CL_Semantics_famTyAV : num -> num -> CL_Term_Term list -> CL_Term_Term) (u:num) (w:num)
    (Ids:CL_Term_Term list) =
    CL_Term_Term_pi (CL_Semantics_idxTyAV u Ids) (CL_Term_Term_sort w)
End
