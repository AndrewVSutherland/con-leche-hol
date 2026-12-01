Theory CL3_SetTheory_Derive_Pair_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Core
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.mem_binUnion  SetTheory_Derive_Pair.lean:44 *)
Theorem CL_SetTheory_mem_binUnion:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(z:'V) (a:'V) (b:'V). L.Mem z (CL_SetTheory_binUnion L a b) <=> L.Mem z a \/ L.Mem z b)
Proof
  pure_rewrite_tac [CL_SetTheory_def, CL_SetTheory_binUnion_def] >>
  rpt strip_tac >>
  asm_simp_tac bool_ss [] >>
  metis_tac[]
QED
