Theory CL3_Model_Inductives_ContAccRel_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_SetTheory_Core CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_Inductives_Positivity
  CL3_Model_Inductives_ContWalk_1 CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3
  CL3_Model_Inductives_ContWalk_4 CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6
  CL3_Model_Inductives_ContWalk_7 CL3_Model_Inductives_ContWalk_8 CL3_Model_Inductives_ContWalk_9
  CL3_Model_Inductives_ContWalk_10 CL3_Model_Inductives_ContWalk_11 CL3_Model_Inductives_ContWalk_12
  CL3_Model_Inductives_ContWalk_13 CL3_Model_Inductives_ContWalk_14 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_ContAccRel_1
  CL3_Model_Inductives_ContAccRel_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.grpVals_length  Model_Inductives_ContAccRel.lean:105 *)
Theorem CL_Model_grpVals_length:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (grp:(CL_Name # CL_Expr) list) (rhop:num -> 'V) (Y:num -> 'V).
       LENGTH (CL_Model_grpVals L D psi grp rhop Y) = LENGTH grp)
Proof
  simp [CL_Model_grpVals_def, LENGTH_MAP]
QED

(* Lean: ConLeche.Model.grpNews_length  Model_Inductives_ContAccRel.lean:109 *)
Theorem CL_Model_grpNews_length:
  !(us:CL_Level list) (ds:CL_Expr list) (hi:num) (grp:(CL_Name # CL_Expr) list).
    LENGTH (CL_grpNews us ds hi grp) = LENGTH grp
Proof
  simp [CL_grpNews_def, LENGTH_MAP]
QED
