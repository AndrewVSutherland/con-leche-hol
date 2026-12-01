Theory CL3_Model_Inductives_GenRecExtra_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Core CL3_Model_Inductives_GenRecExtra_2
  CL3_Model_Inductives_GenRecExtra_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.getD_take'  Model_Inductives_GenRecExtra.lean:805 *)
Theorem CL_Model_getD_take':
  !(l:'alpha list) (n:num) (q:num) (x:'alpha). q < n ==> CL_List_getD (TAKE n l) q x = CL_List_getD l q x
Proof
  Induct >> rw[] >> Cases_on `n` >> gvs[] >> Cases_on `q` >>
  gvs[CLT_PreludeTheory.CL_List_getD_def, CLT_PreludeTheory.CL_Option_getD_def, oEL_THM]
QED

(* Lean: ConLeche.Model.getD_drop'  Model_Inductives_GenRecExtra.lean:810 *)
Theorem CL_Model_getD_drop':
  !(l:'alpha list) (n:num) (q:num) (x:'alpha). CL_List_getD (DROP n l) q x = CL_List_getD l (n + q) x
Proof
  Induct >> rw[] >> Cases_on `n` >> gvs[] >>
  gvs[CLT_PreludeTheory.CL_List_getD_def, CLT_PreludeTheory.CL_Option_getD_def, oEL_THM, ADD_CLAUSES] >>
  first_x_assum (qspecl_then [`n'`,`q`,`x`] mp_tac) >> simp[CLT_PreludeTheory.CL_List_getD_def, CLT_PreludeTheory.CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.getD_map_pt  Model_Inductives_GenRecExtra.lean:814 *)
Theorem CL_Model_getD_map_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(f:CL_Term_Term -> 'V) (l:CL_Term_Term list) (q:num).
       q < LENGTH l ==>
       CL_List_getD (MAP f l) q (CL_SetTheory_pt L) = f (CL_List_getD l q CL_Term_instInhabitedTerm))
Proof
  ntac 3 strip_tac >> Induct >> rw[] >> Cases_on `q` >>
  gvs[CLT_PreludeTheory.CL_List_getD_def, CLT_PreludeTheory.CL_Option_getD_def, oEL_THM]
QED
