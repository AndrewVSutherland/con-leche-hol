Theory CL3_Model_Rules_Motive_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_Model_Rules_Motive CLT_Semantics_Sat CLT_SetTheory_Core
  CLT_SetTheory_Derive_TypeU CLT_Model_Currency
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.GradedTy.graded  Model_Rules_Motive.lean:70 *)
Theorem CL_Model_Rules_GradedTy_graded:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Deltaa:CL_Term_Term list) (ta:CL_Term_Term).
       CL_Model_Rules_GradedTy L Deltaa ta ==> CL_Model_Rules_Graded L Deltaa ta)
Proof
  rw [CL_Model_Rules_GradedTy_def, CL_Model_Rules_Graded_def,
      CL_Model_WellDenotedTy_def] >> metis_tac []
QED
