Theory CL3_Term_Const_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Term_Const CLT_Term_Syntax CL_T3TeleS CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Term.emptyT  Term_Const.lean:25 *)
Definition CL_Term_emptyT_def:
  (CL_Term_emptyT : num -> CL_Term_Term) (u:num) = CL_Term_Term_const CL_Term_BConst_empty [u]
End
(* Lean: ConLeche.Term.lv_le_levMax  Term_Const.lean:44 *)
Theorem CL_Term_lv_le_levMax:
  !(us:num list) (m:num). CL_Term_lv us m <= CL_Term_levMax us
Proof
  Induct_on `us`
  >- simp [CL_Term_lv_def, CL_List_getD_def, oEL_def, CL_Option_getD_def]
  >> Cases_on `m`
  >> gs [CL_Term_lv_def, CL_List_getD_def, oEL_def, CL_Option_getD_def,
         CL_Term_levMax_def, MAX_LE]
QED
