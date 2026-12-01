Theory CL3_SetModel_TupleTower_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CLT_SetTheory_Core CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2
  CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6
  CL3_SetModel_TupleTower_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.Tower.mkTower_inj  SetModel_TupleTower.lean:326 *)
Theorem CL_SetTheory_Tower_mkTower_inj:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ass:'V list) (bs:'V list).
       LENGTH ass = LENGTH bs ==>
       CL_SetTheory_Tower_mkTower L ass = CL_SetTheory_Tower_mkTower L bs ==>
       ass = bs)
Proof
  rw [LIST_EQ_REWRITE] >>
  metis_tac [CL_SetTheory_Tower_projS_mkTower]
QED
