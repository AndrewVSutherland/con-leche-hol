Theory CL3_Verify_Denote_Lemmas_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Term_Syntax CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Term.Term.mkAppN_append  Verify_Denote_Lemmas.lean:285 *)
Theorem CL_Term_Term_mkAppN_append:
  !(f:CL_Term_Term) (ass:CL_Term_Term list) (bs:CL_Term_Term list).
    CL_Term_Term_mkAppN f (ass ++ bs) = CL_Term_Term_mkAppN (CL_Term_Term_mkAppN f ass) bs
Proof
  Induct_on `ass` >> simp [CL_Term_Term_mkAppN_def]
QED
