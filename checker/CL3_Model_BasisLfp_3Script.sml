Theory CL3_Model_BasisLfp_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_SetTheory_Derive_Pt CLT_SetTheory_Core CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_BasisLfp_1 CL3_Model_BasisLfp_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.lfp0_idx  Model_BasisLfp.lean:86 *)
Theorem CL_Model_lfp0_idx:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nm:CL_Name) (w:(CL_Name -> num) -> num) (FF:'V -> 'V) (inj:num -> 'V list -> 'V) (n:num) (cn:num -> CL_Name) (flds:num -> CL_Term_Term list) (psi:CL_Name -> num) (rhop:num -> 'V) (c:num).
       CL_Model_LfpDatum_idx L (CL_Model_lfp0 L nm w FF inj n cn flds) psi rhop c = CL_SetTheory_unitSet L)
Proof
  simp [CL_Model_LfpDatum_idx_def, CL_Model_lfp0_def, CL_Model_idxSet_nil]
QED
