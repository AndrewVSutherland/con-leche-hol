Theory CL3_Model_IndDomGrade_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CLT_Term_Syntax CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CLT_SetModel_Ops
  CLT_Semantics_Interp CL_Semantics_WellDenoted_1 CL_Model_Rules_RedSoundKit_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.WellDenoted_app_arg  Model_IndDomGrade.lean:33 *)
Theorem CL_Model_WellDenoted_app_arg:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (g:CL_Term_Term) (a:CL_Term_Term).
       CL_Semantics_WellDenoted L rho (CL_Term_Term_app g a) ==> CL_Semantics_WellDenoted L rho a)
Proof
  simp [CL_Semantics_WellDenoted_app]
QED
(* Lean: ConLeche.Model.WellDenoted_mkAppN_args  Model_IndDomGrade.lean:38 *)
Theorem CL_Model_WellDenoted_mkAppN_args:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (ass:CL_Term_Term list) (g:CL_Term_Term).
       CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN g ass) ==>
       (!(a:CL_Term_Term). MEM a ass ==> CL_Semantics_WellDenoted L rho a))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `ass`
  >- simp []
  >> simp [CL_Term_Term_mkAppN_def]
  >> metis_tac [CL_Model_Rules_mkAppN_head, CL_Model_WellDenoted_app_arg]
QED
