Theory CL3_Model_Rules_InferSoundKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted CLT_Semantics_Sat
  CLT_SetTheory_Core CLT_Model_Currency CLT_SetTheory_Derive_TypeU CL3_Semantics_Hoist_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.WellDenoted.hoist_piTy  Model_Rules_InferSoundKit.lean:48 *)
Theorem CL_Semantics_WellDenoted_hoist_piTy:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Deltaa:CL_Term_Term list) (A:CL_Term_Term) (B:CL_Term_Term).
       (!(rho:num -> 'V).
          CL_Semantics_Sat L Deltaa rho ==> CL_Semantics_WellDenoted L rho (CL_Term_Term_pi A B)) ==>
       (!(rho:num -> 'V). CL_Semantics_Sat L Deltaa rho ==> CL_Model_WellDenotedTy L rho A) /\
       (!(rho:num -> 'V). CL_Semantics_Sat L (A :: Deltaa) rho ==> CL_Semantics_WellDenoted L rho B))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> disch_tac >>
  drule_then (qspecl_then [‘Deltaa’, ‘A’, ‘B’] mp_tac)
    CL_Semantics_WellDenoted_hoist_pi >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  conj_tac >- (
    gen_tac >> disch_tac >>
    qpat_x_assum ‘!r. _ ==> CL_Semantics_WellDenoted _ r (CL_Term_Term_pi _ _)’
      (qspec_then ‘rho’ mp_tac) >>
    simp [CL_Semantics_WellDenoted_pi, CL_Model_WellDenotedTy_def]) >>
  first_assum ACCEPT_TAC
QED
