Theory CL3_SetModel_Ops_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Core CLT_SetModel_Ops CLT_SetTheory_Derive_Pt CL3_SetModel_Ops_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetModel.piV_univ_eq_pos  SetModel_Ops.lean:510 *)
Theorem CL_SetModel_piV_univ_eq_pos:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(v:num).
       v <> 0 ==>
       (!(A:'V) (x:'V).
          L.Mem x A ==>
          (!(B:'V -> 'V).
             (!(y:'V). L.Mem y A ==> (?(w:num). B y = CL_SetTheory_univ L w)) ==>
             CL_SetModel_piV L A B = CL_SetModel_piR L v A B)))
Proof
  rpt strip_tac >>
  `~L.Mem (B x) (CL_SetTheory_univZero L)` by
    metis_tac [CL_SetModel_univ_not_mem_univZero] >>
  metis_tac [CL_SetModel_piV_eq_pos]
QED
