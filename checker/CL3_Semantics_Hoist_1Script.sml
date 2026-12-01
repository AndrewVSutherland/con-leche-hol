Theory CL3_Semantics_Hoist_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted
  CLT_Semantics_Sat CLT_SetTheory_Core CLT_SetTheory_Derive_TypeU
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.WellDenoted.hoist_pi  Semantics_Hoist.lean:26 *)
Theorem CL_Semantics_WellDenoted_hoist_pi:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Deltaa:CL_Term_Term list) (A:CL_Term_Term) (B:CL_Term_Term).
       (!(rho:num -> 'V).
          CL_Semantics_Sat L Deltaa rho ==> CL_Semantics_WellDenoted L rho (CL_Term_Term_pi A B)) ==>
       (!(rho:num -> 'V). CL_Semantics_Sat L Deltaa rho ==> CL_Semantics_WellDenoted L rho A) /\
       (!(rho:num -> 'V). CL_Semantics_Sat L (A :: Deltaa) rho ==> CL_Semantics_WellDenoted L rho B))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  conj_tac >-
    (rpt strip_tac >> first_x_assum (qspec_then `rho` mp_tac) >>
     simp [CL_Semantics_WellDenoted_pi]) >>
  rpt strip_tac >>
  `CL_Semantics_Sat L Deltaa (\j. rho (j + 1))` by
    metis_tac [CL_Semantics_Sat_tail] >>
  `L.Mem (rho 0) (CL_Semantics_interp L (\j. rho (j + 1)) A)` by
    (qpat_x_assum `CL_Semantics_Sat L (A::Deltaa) rho` mp_tac >>
     simp [CL_Semantics_Sat_def] >>
     disch_then (qspecl_then [`0`, `A`] mp_tac) >> simp [oEL_def]) >>
  `CL_Semantics_WellDenoted L (CL_Semantics_cons (rho 0) (\j. rho (j + 1))) B` by
    (qpat_x_assum `!r. CL_Semantics_Sat L Deltaa r ==> _` 
       (qspec_then `\j. rho (j + 1)` mp_tac) >>
     simp [CL_Semantics_WellDenoted_pi]) >>
  `CL_Semantics_cons (rho 0) (\j. rho (j + 1)) = rho` by
    (rw [FUN_EQ_THM] >> Cases_on `x` >> simp [CL_Semantics_cons_def, ADD1]) >>
  fs []
QED
