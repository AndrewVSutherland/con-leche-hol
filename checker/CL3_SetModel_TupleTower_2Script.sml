Theory CL3_SetModel_TupleTower_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CLT_SetTheory_Core CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Pt
  CL_SetTheory_Derive_Sigma_1 CL3_SetModel_TupleTower_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.Tower.projList  SetModel_TupleTower.lean:103 *)
Definition CL_SetTheory_Tower_projList_def:
  (CL_SetTheory_Tower_projList : 'V CL_SetTheory_ops -> num -> 'V -> 'V list) (L:'V CL_SetTheory_ops) 0 _ =
    [] /\
  (CL_SetTheory_Tower_projList : 'V CL_SetTheory_ops -> num -> 'V -> 'V list) (L:'V CL_SetTheory_ops)
    (SUC (n:num))
    (x:'V) =
    CL_SetTheory_sfst L x :: CL_SetTheory_Tower_projList L n (CL_SetTheory_ssnd L x)
End

(* Lean: ConLeche.SetTheory.Tower.dropS  SetModel_TupleTower.lean:108 *)
Definition CL_SetTheory_Tower_dropS_def:
  (CL_SetTheory_Tower_dropS : 'V CL_SetTheory_ops -> num -> 'V -> 'V) (L:'V CL_SetTheory_ops) 0 (x:'V) = x /\
  (CL_SetTheory_Tower_dropS : 'V CL_SetTheory_ops -> num -> 'V -> 'V) (L:'V CL_SetTheory_ops) (SUC (k:num))
    (x:'V) =
    CL_SetTheory_Tower_dropS L k (CL_SetTheory_ssnd L x)
End

(* Lean: ConLeche.SetTheory.Tower.projS_add_dropS  SetModel_TupleTower.lean:117 *)
Theorem CL_SetTheory_Tower_projS_add_dropS:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(i:num) (k:num) (x:'V).
       CL_SetTheory_Tower_projS L (i + k) x = CL_SetTheory_Tower_projS L i (CL_SetTheory_Tower_dropS L k x))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `k` >>
  simp [ADD_CLAUSES, CL_SetTheory_Tower_projS_def, CL_SetTheory_Tower_dropS_def]
QED

(* Lean: ConLeche.SetTheory.Tower.dropS_pt  SetModel_TupleTower.lean:123 *)
Theorem CL_SetTheory_Tower_dropS_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(k:num). CL_SetTheory_Tower_dropS L k (CL_SetTheory_pt L) = CL_SetTheory_pt L)
Proof
  gen_tac >> strip_tac >> Induct_on `k` >>
  simp [CL_SetTheory_Tower_dropS_def, CL_SetTheory_ssnd_pt]
QED
