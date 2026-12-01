Theory CL3_Model_Inductives_ContN2_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Sigma CLT_SetTheory_Core CLT_SetTheory_Derive_Pt
  CLT_SetTheory_Derive_Pair CL_SetTheory_Derive_Graphs_1 CL3_SetTheory_Derive_Sigma_1
  CL3_SetTheory_Derive_Sigma_2 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.sigmaSet_congr  Model_Inductives_ContN2.lean:245 *)
Theorem CL_Model_sigmaSet_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (A:'V) (B:'V -> 'V) (B':'V -> 'V).
       (!(x:'V). L.Mem x A ==> B x = B' x) ==>
       CL_SetTheory_sigmaSet L u A B = CL_SetTheory_sigmaSet L u A B')
Proof
  rpt strip_tac >> Cases_on `u = 0`
  >- (simp [CL_SetTheory_sigmaSet_zero] >> AP_TERM_TAC >> metis_tac []) >>
  simp [CL_SetTheory_sigmaSet_pos] >>
  `!X Y. (!z. L.Mem z X <=> L.Mem z Y) ==> X = Y` by fs [CL_SetTheory_def] >>
  first_x_assum irule >> simp [CL_SetTheory_mem_sigmaPairs] >> metis_tac []
QED
