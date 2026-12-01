Theory CL3_Model_Inductives_GenSynKit_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CL3_Term_Syntax_1 CL3_Term_Syntax_2 CL3_Model_Inductives_GenSynKit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.sizeOf_le_mkAppN  Model_Inductives_GenSynKit.lean:138 *)
(* Lean's sizeOf on Term is rendered by the size function HOL's Datatype generates (CL_Term_Term_size);
   it agrees with Lean's on every constructor used in the proof (app: 1 + sizes). *)
Theorem CL_Model_sizeOf_le_mkAppN:
  !(ass:CL_Term_Term list) (f:CL_Term_Term).
    CL_Term_Term_size f <= CL_Term_Term_size (CL_Term_Term_mkAppN f ass)
Proof
  Induct_on `ass` >> simp[CL_Term_Term_mkAppN_def] >>
  rpt strip_tac >> first_x_assum (qspec_then `CL_Term_Term_app f h` assume_tac) >>
  fs[CL_Term_Term_size_def]
QED
