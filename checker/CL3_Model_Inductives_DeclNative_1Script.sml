Theory CL3_Model_Inductives_DeclNative_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Core CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.spineFit_take  Model_Inductives_DeclNative.lean:27 *)
Theorem CL_Model_spineFit_take:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (rho:num -> 'V) (ass:'V list).
       CL_Semantics_SpineFit L rho Fs ass ==>
       (!(i:num). i <= LENGTH Fs ==> CL_Semantics_SpineFit L rho (TAKE i Fs) (TAKE i ass)))
Proof
  gen_tac >> disch_tac >>
  `!i Fs rho ass. i <= LENGTH Fs /\ CL_Semantics_SpineFit L rho Fs ass ==>
     CL_Semantics_SpineFit L rho (TAKE i Fs) (TAKE i ass)` suffices_by metis_tac [] >>
  Induct_on `i` >- simp [CL_Semantics_SpineFit_def] >>
  Cases_on `Fs` >> Cases_on `ass` >>
  simp [CL_Semantics_SpineFit_def] >>
  metis_tac []
QED
