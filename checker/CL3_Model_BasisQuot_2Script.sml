Theory CL3_Model_BasisQuot_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_Value CL_SetModel_Ops_3 CLT_SetTheory_Derive_Univ CLT_SetTheory_Core CLT_SetModel_Ops
  CLT_SetTheory_Derive_TypeU CL3_Model_BasisQuot_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.IsTy_relSpace  Model_BasisQuot.lean:213 *)
Theorem CL_Model_IsTy_relSpace:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(Aset:'V). CL_SetTheory_IsTy L (CL_SetModel_relSpace L Aset))
Proof
  simp [CL_SetModel_relSpace_def, CL_SetModel_IsTy_piV]
QED
