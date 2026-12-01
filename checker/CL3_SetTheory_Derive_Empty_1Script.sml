Theory CL3_SetTheory_Derive_Empty_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CL_SetTheory_Derive_Empty_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.eq_empty  SetTheory_Derive_Empty.lean:36 *)
Theorem CL_SetTheory_eq_empty:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> (!(x:'V). (!(z:'V). ~L.Mem z x) ==> x = CL_SetTheory_empty L)
Proof
  rpt strip_tac >>
  drule_then assume_tac CL_SetTheory_not_mem_empty >>
  qpat_x_assum ‘CL_SetTheory L’
    (irule o CONJUNCT1 o REWRITE_RULE [CL_SetTheory_def]) >>
  simp []
QED
