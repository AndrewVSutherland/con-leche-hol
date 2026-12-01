Theory CL3_Semantics_Tower_SumTower_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2
  CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6
  CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.sumFibre  Semantics_Tower_SumTower.lean:558 *)
Definition CL_Semantics_sumFibre_def:
  (CL_Semantics_sumFibre : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> CL_Term_Term list list -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (w:num)
    (rho:num -> 'V)
    (Fss:CL_Term_Term list list)
    (i:num) =
    case oEL i Fss of
      SOME (Fs:CL_Term_Term list) =>
          CL_SetTheory_Tower_towerSet L w (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs)
    | NONE => CL_SetTheory_empty L
End

(* Lean: ConLeche.Semantics.sumFibre_of_getElem?  Semantics_Tower_SumTower.lean:565 *)
Theorem CL_Semantics_sumFibre_of_getElemQ:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (rho:num -> 'V) (Fss:CL_Term_Term list list) (i:num) (Fs:CL_Term_Term list).
       oEL i Fss = SOME Fs ==>
       CL_Semantics_sumFibre L w rho Fss i =
         CL_SetTheory_Tower_towerSet L w (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs))
Proof
  rw [CL_Semantics_sumFibre_def]
QED

(* Lean: ConLeche.Semantics.sumFibre_of_ge  Semantics_Tower_SumTower.lean:570 *)
Theorem CL_Semantics_sumFibre_of_ge:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (rho:num -> 'V) (Fss:CL_Term_Term list list) (i:num).
       LENGTH Fss <= i ==> CL_Semantics_sumFibre L w rho Fss i = CL_SetTheory_empty L)
Proof
  rw [CL_Semantics_sumFibre_def, oEL_THM, GSYM NOT_LESS]
QED
