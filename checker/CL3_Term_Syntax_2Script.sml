Theory CL3_Term_Syntax_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CL3_Term_Syntax_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Term.Term.mkAppN_cons  Term_Syntax.lean:229 *)
Theorem CL_Term_Term_mkAppN_cons:
  !(f:CL_Term_Term) (a:CL_Term_Term) (ass:CL_Term_Term list).
    CL_Term_Term_mkAppN f (a :: ass) = CL_Term_Term_mkAppN (CL_Term_Term_app f a) ass
Proof
  simp [CL_Term_Term_mkAppN_def]
QED
