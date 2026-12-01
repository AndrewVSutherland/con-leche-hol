Theory CL3_Semantics_Tower_BlockTower_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CLT_SetTheory_Core CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2
  CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5
  CL3_Semantics_Tower_BlockTower_6 CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8
  CL3_Semantics_Tower_BlockTower_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.projS_ndMkTowerSet_zero  Semantics_Tower_BlockTower.lean:886 *)
Theorem CL_Semantics_projS_ndMkTowerSet_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (Xs:num -> 'V) (c:num).
       c < k ==> CL_SetTheory_Tower_projS L c (CL_Semantics_ndMkTowerSet L Xs 0 k) = Xs c)
Proof
  rpt strip_tac >>
  drule CL_Semantics_projS_ndMkTowerSet >>
  disch_then (qspecl_then [`Xs`, `k`, `0`, `c`] mp_tac) >>
  simp []
QED
