Theory CL3_Semantics_Inductives_TeleAcc_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Core CLT_Semantics_Interp CLT_Semantics_Sat CL_Semantics_Sat_1
  CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2 CL3_Semantics_Inductives_HoleAcc_1
  CL3_Semantics_Inductives_HoleAcc_2 CL3_Semantics_Inductives_HoleAcc_3 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Inductives_TeleAcc_1 CL3_Semantics_Inductives_TeleAcc_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.FrameRel.underBothTele  Semantics_Inductives_TeleAcc.lean:340 *)
Definition CL_Semantics_FrameRel_underBothTele_def:
  (CL_Semantics_FrameRel_underBothTele : 'V CL_SetTheory_ops -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term list -> (num -> 'V) -> (num -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    [] =
    R /\
  (CL_Semantics_FrameRel_underBothTele : 'V CL_SetTheory_ops -> ((num -> 'V) -> (num -> 'V) -> bool) -> CL_Term_Term list -> (num -> 'V) -> (num -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list)) =
    CL_Semantics_FrameRel_underBothTele L (CL_Semantics_FrameRel_underBoth L R FF) Fs
End

(* Lean: ConLeche.Semantics.FrameRel.underBothTele_consList  Semantics_Inductives_TeleAcc.lean:346 *)
Theorem CL_Semantics_FrameRel_underBothTele_consList:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:(num -> 'V) -> (num -> 'V) -> bool) (rho:num -> 'V) (rho':num -> 'V) (Fs:CL_Term_Term list) (ass:'V list).
       R rho rho' ==>
       CL_Semantics_SpineFit L rho Fs ass ==>
       CL_Semantics_SpineFit L rho' Fs ass ==>
       CL_Semantics_FrameRel_underBothTele L R Fs (CL_Semantics_consList ass rho)
         (CL_Semantics_consList ass rho'))
Proof
  gen_tac >> disch_tac >>
  qmatch_goalsub_abbrev_tac `CL_Semantics_FrameRel_underBothTele LL` >>
  qsuff_tac `!Fs R rho rho' ass.
    R rho rho' ==> CL_Semantics_SpineFit LL rho Fs ass ==>
    CL_Semantics_SpineFit LL rho' Fs ass ==>
    CL_Semantics_FrameRel_underBothTele LL R Fs
      (CL_Semantics_consList ass rho) (CL_Semantics_consList ass rho')`
  >- metis_tac[] >>
  Induct >> rpt gen_tac >> Cases_on `ass` >>
  simp [CL_Semantics_FrameRel_underBothTele_def, CL_Semantics_consList_def,
        CL_Semantics_SpineFit_def] >>
  rpt strip_tac >> first_x_assum irule >>
  simp [CL_Semantics_FrameRel_underBoth_def] >> metis_tac[]
QED

(* Lean: ConLeche.Semantics.underBoth_eq_of_eqOn  Semantics_Inductives_TeleAcc.lean:360 *)
Theorem CL_Semantics_underBoth_eq_of_eqOn:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:(num -> 'V) -> (num -> 'V) -> bool) (Delta:CL_Term_Term list) (A:CL_Term_Term) (B:CL_Term_Term).
       (!(rho:num -> 'V).
          CL_Semantics_Sat L Delta rho ==> CL_Semantics_interp L rho A = CL_Semantics_interp L rho B) ==>
       (!(rho:num -> 'V) (rho':num -> 'V).
          R rho rho' ==> CL_Semantics_Sat L Delta rho /\ CL_Semantics_Sat L Delta rho') ==>
       CL_Semantics_FrameRel_underBoth L R A = CL_Semantics_FrameRel_underBoth L R B)
Proof
  rpt strip_tac >> rw [FUN_EQ_THM, CL_Semantics_FrameRel_underBoth_def] >>
  eq_tac >> strip_tac >> metis_tac[]
QED

(* Lean: ConLeche.Semantics.underBoth_dom  Semantics_Inductives_TeleAcc.lean:374 *)
Theorem CL_Semantics_underBoth_dom:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:(num -> 'V) -> (num -> 'V) -> bool) (Delta:CL_Term_Term list) (A:CL_Term_Term).
       (!(rho:num -> 'V) (rho':num -> 'V).
          R rho rho' ==> CL_Semantics_Sat L Delta rho /\ CL_Semantics_Sat L Delta rho') ==>
       (!(sigma:num -> 'V) (sigma':num -> 'V).
          CL_Semantics_FrameRel_underBoth L R A sigma sigma' ==>
          CL_Semantics_Sat L (A :: Delta) sigma /\ CL_Semantics_Sat L (A :: Delta) sigma'))
Proof
  rw [CL_Semantics_FrameRel_underBoth_def] >>
  metis_tac [CL_Semantics_Sat_cons]
QED
