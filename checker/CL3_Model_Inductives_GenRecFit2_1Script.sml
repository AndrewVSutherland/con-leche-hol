Theory CL3_Model_Inductives_GenRecFit2_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT_SetTheory_Derive_Pt CLT_SetTheory_Core CLT_Term_Syntax CLT_Semantics_Interp
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.list_eq_of_getD  Model_Inductives_GenRecFit2.lean:65 *)
Theorem CL_Model_list_eq_of_getD:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(l1:'V list) (l2:'V list).
       LENGTH l1 = LENGTH l2 ==>
       (!(q:num).
          q < LENGTH l1 ==> CL_List_getD l1 q (CL_SetTheory_pt L) = CL_List_getD l2 q (CL_SetTheory_pt L)) ==>
       l1 = l2)
Proof
  rpt strip_tac >>
  simp [LIST_EQ_REWRITE] >> rpt strip_tac >>
  rename1 `EL i l1 = EL i l2` >>
  qpat_x_assum `!q. _` (qspec_then `i` mp_tac) >>
  fs [CL_List_getD_def, oEL_THM, CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.getD_map_interp  Model_Inductives_GenRecFit2.lean:73 *)
Theorem CL_Model_getD_map_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (ts:CL_Term_Term list) (q:num).
       q < LENGTH ts ==>
       CL_List_getD (MAP (CL_Semantics_interp L rho) ts) q (CL_SetTheory_pt L) =
         CL_Semantics_interp L rho (CL_List_getD ts q CL_Term_instInhabitedTerm))
Proof
  rw [CL_List_getD_def, oEL_THM, CL_Option_getD_def, EL_MAP]
QED
