Theory CL3_SetTheory_Derive_Choice_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Core CLT_SetTheory_Derive_Choice
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.schoice_mem  SetTheory_Derive_Choice.lean:31 *)
Theorem CL_SetTheory_schoice_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(A:'V) (x:'V). L.Mem x A ==> L.Mem (CL_SetTheory_schoice L A) A)
Proof
  rpt strip_tac >>
  `?y. L.Mem y A` by (qexists_tac `x` >> simp []) >>
  simp [CL_SetTheory_schoice_def] >>
  metis_tac [SELECT_AX]
QED
