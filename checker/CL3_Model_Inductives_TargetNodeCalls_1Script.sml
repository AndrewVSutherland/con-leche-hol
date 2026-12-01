Theory CL3_Model_Inductives_TargetNodeCalls_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Core
  CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Sep
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.lfpTuple_congr_Is  Model_Inductives_TargetNodeCalls.lean:53 *)
Theorem CL_Model_lfpTuple_congr_Is:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (Is:num -> 'V) (Is':num -> 'V) (Phi:(num -> 'V) -> num -> 'V).
       (!(m:num). m < k ==> Is m = Is' m) ==>
       (!(m:num). m < k ==> CL_SetTheory_lfpTuple L w k Is Phi m = CL_SetTheory_lfpTuple L w k Is' Phi m))
Proof
  rpt strip_tac >>
  `CL_SetTheory_IsClosedTuple L w k Is Phi = CL_SetTheory_IsClosedTuple L w k Is' Phi` by
    (simp [FUN_EQ_THM, CL_SetTheory_IsClosedTuple_def, CL_SetTheory_InTupleSpace_def,
           CL_SetTheory_TupleLe_def] >>
     metis_tac []) >>
  simp [CL_SetTheory_lfpTuple_def] >>
  `(\x. CL_SetTheory_IsClosedTuple L w k Is Phi x) = (\x. CL_SetTheory_IsClosedTuple L w k Is' Phi x)`
    by simp [] >>
  fs [ETA_THM]
QED
