Theory CL3_SetModel_TupleTower_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Core CLT_SetTheory_Derive_Sigma CLT_SetModel_TupleTower CLT_SetTheory_Derive_Pt
  CL_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_1 CL3_SetTheory_Derive_Sigma_2
  CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.Tower.projList_length  SetModel_TupleTower.lean:155 *)
Theorem CL_SetTheory_Tower_projList_length:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(n:num) (x:'V). LENGTH (CL_SetTheory_Tower_projList L n x) = n)
Proof
  gen_tac >> strip_tac >> Induct_on `n` >>
  simp [CL_SetTheory_Tower_projList_def]
QED

(* Lean: ConLeche.SetTheory.Tower.projList_get  SetModel_TupleTower.lean:159 *)
Theorem CL_SetTheory_Tower_projList_get:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (i:num) (x:'V).
       i < n ==> EL i (CL_SetTheory_Tower_projList L n x) = CL_SetTheory_Tower_projS L i x)
Proof
  gen_tac >> strip_tac >> Induct_on `n`
  >- simp [] >>
  Cases_on `i` >>
  simp [CL_SetTheory_Tower_projList_def, CL_SetTheory_Tower_projS_def, EL]
QED

(* Lean: ConLeche.SetTheory.Tower.projList_take  SetModel_TupleTower.lean:165 *)
Theorem CL_SetTheory_Tower_projList_take:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (i:num) (x:'V).
       i <= n ==> TAKE i (CL_SetTheory_Tower_projList L n x) = CL_SetTheory_Tower_projList L i x)
Proof
  gen_tac >> strip_tac >> Induct_on `n`
  >- (Cases_on `i` >> simp [CL_SetTheory_Tower_projList_def]) >>
  Cases_on `i` >> simp [CL_SetTheory_Tower_projList_def, TAKE_def]
QED

(* Lean: ConLeche.SetTheory.Tower.projList_mkTower  SetModel_TupleTower.lean:172 *)
Theorem CL_SetTheory_Tower_projList_mkTower:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (ass:'V list).
       LENGTH ass = n ==> CL_SetTheory_Tower_projList L n (CL_SetTheory_Tower_mkTower L ass) = ass)
Proof
  gen_tac >> strip_tac >> Induct_on `ass` >>
  simp [CL_SetTheory_Tower_projList_def, CL_SetTheory_Tower_mkTower_def,
        CL_SetTheory_sfst_spair, CL_SetTheory_ssnd_spair]
QED

(* Lean: ConLeche.SetTheory.Tower.projList_pt  SetModel_TupleTower.lean:180 *)
Theorem CL_SetTheory_Tower_projList_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num). CL_SetTheory_Tower_projList L n (CL_SetTheory_pt L) = REPLICATE n (CL_SetTheory_pt L))
Proof
  gen_tac >> strip_tac >> Induct_on `n` >>
  simp [CL_SetTheory_Tower_projList_def,
        CL_SetTheory_sfst_pt, CL_SetTheory_ssnd_pt]
QED
