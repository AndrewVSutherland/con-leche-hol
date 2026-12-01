Theory CL3_Model_WellDenotedTransport_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CLT_Term_Syntax CL_Semantics_Sat_1 CL_Model_WellDenotedTransport_1 CLT_Term_Subst
  CLT_Semantics_Sat CLT_SetTheory_Core CL_Term_Subst_1 CLT_Model_Currency
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.WellDenotedTy.hoist_lift  Model_WellDenotedTransport.lean:56 *)
Theorem CL_Model_WellDenotedTy_hoist_lift:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Deltaa:CL_Term_Term list) (X:CL_Term_Term) (e:CL_Term_Term).
       (!(rho:num -> 'V). CL_Semantics_Sat L Deltaa rho ==> CL_Model_WellDenotedTy L rho e) ==>
       (!(rho:num -> 'V).
          CL_Semantics_Sat L (X :: Deltaa) rho ==> CL_Model_WellDenotedTy L rho (CL_Term_Term_lift e)))
Proof
  rpt strip_tac >>
  simp [CL_Term_Term_lift_def, CL_Model_WellDenotedTy_liftN,
        CL_Semantics_shiftE_zero] >>
  first_x_assum irule >>
  metis_tac [CL_Semantics_Sat_tail]
QED
