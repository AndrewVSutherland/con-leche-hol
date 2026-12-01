Theory CL3_Model_Inductives_FixKit_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_Model_Env_Laws CLT_SetTheory_Core
  CLT_Semantics_Tower_TowerKit CL3_Model_Inductives_StructEntryKit_1 CL3_Model_Inductives_StructEntryKit_2
  CL3_Model_Inductives_StructEntryKit_3 CL3_Model_Inductives_StructEntryKit_4
  CL3_Model_Inductives_StructEntryKit_5 CL3_Model_Inductives_StructEntryKit_6
  CL3_Model_Inductives_StructEntryKit_7 CL3_Model_Inductives_StructEntryKit_8
  CL3_Model_Inductives_StructEntryKit_9 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2 CL3_Model_Inductives_FixKit_3
  CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6 CL3_Model_Inductives_FixKit_7
  CL3_Model_Inductives_FixKit_8 CL3_Model_Inductives_FixKit_9 CL3_Model_Inductives_FixKit_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.spineFit_of_famFit  Model_Inductives_FixKit.lean:801 *)
Theorem CL_Model_spineFit_of_famFit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(pps:CL_Term_Term list) (L1:CL_Term_Term) (B:CL_Term_Term) (rho:num -> 'V) (ts:'V list).
       L1 = CL_Semantics_mkLamsAV pps B ==>
       LENGTH ts = LENGTH pps ==>
       CL_Model_FamFit L rho L1 ts ==>
       CL_Semantics_SpineFit L rho pps ts)
Proof
  rw [CL_Model_FamFit_def] >> fs [] >>
  metis_tac [CL_Model_spineFit_of_wellDenoted_mkAppN_lam]
QED
