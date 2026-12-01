Theory CL3_SetModel_TupleTower_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CLT_SetTheory_Derive_Sigma CLT_SetTheory_Core CLT_SetTheory_Derive_Pt
  CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2 CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2
  CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.Tower.projS_mkTower  SetModel_TupleTower.lean:236 *)
Theorem CL_SetTheory_Tower_projS_mkTower:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(i:num) (ass:'V list).
       i < LENGTH ass ==> CL_SetTheory_Tower_projS L i (CL_SetTheory_Tower_mkTower L ass) = EL i ass)
Proof
  gen_tac >> strip_tac >> Induct_on `i` >> Cases_on `ass` >>
  simp [CL_SetTheory_Tower_mkTower_def, CL_SetTheory_Tower_projS_def,
        CL_SetTheory_sfst_spair, CL_SetTheory_ssnd_spair, EL]
QED

(* Lean: ConLeche.SetTheory.Tower.projList_mkTower_take  SetModel_TupleTower.lean:249 *)
Theorem CL_SetTheory_Tower_projList_mkTower_take:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(fs:'V list) (i:num).
       i <= LENGTH fs ==>
       CL_SetTheory_Tower_projList L i (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])) =
         TAKE i fs)
Proof
  rpt strip_tac >>
  `CL_SetTheory_Tower_projList L (LENGTH (fs ++ [CL_SetTheory_pt L]))
     (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])) =
     fs ++ [CL_SetTheory_pt L]` by simp [CL_SetTheory_Tower_projList_mkTower] >>
  `i <= LENGTH (fs ++ [CL_SetTheory_pt L])` by (simp [] >> decide_tac) >>
  drule CL_SetTheory_Tower_projList_take >>
  disch_then (qspecl_then [`LENGTH (fs ++ [CL_SetTheory_pt L])`, `i`,
    `CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])`] mp_tac) >>
  simp [listTheory.TAKE_APPEND1]
QED

(* Lean: ConLeche.SetTheory.Tower.projS_mkTower_getD  SetModel_TupleTower.lean:258 *)
Theorem CL_SetTheory_Tower_projS_mkTower_getD:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(fs:'V list) (i:num).
       i < LENGTH fs ==>
       CL_SetTheory_Tower_projS L i (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])) =
         CL_List_getD fs i (CL_SetTheory_pt L))
Proof
  rpt strip_tac >>
  `i < LENGTH (fs ++ [CL_SetTheory_pt L])` by (simp [] >> decide_tac) >>
  simp [CL_SetTheory_Tower_projS_mkTower, EL_APPEND_EQN,
        CL_List_getD_def, CL_Option_getD_def, oEL_THM]
QED
