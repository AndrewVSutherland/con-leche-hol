Theory CL3_Model_Cover_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CLT_Kernel_Env CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.nodup_one  Model_Cover.lean:766 *)
Theorem CL_Model_nodup_one:
  !(n:CL_Name). ALL_DISTINCT [n]
Proof
  simp []
QED

(* Lean: ConLeche.Model.lfpAll_one  Model_Cover.lean:770 *)
Theorem CL_Model_lfpAll_one:
  !(env':CL_Env) (D:'V CL_Model_LfpDatum) (n:CL_Name) (c:CL_ConstantInfo).
    D.k = 1 ==>
    CL_Model_LfpDatum_member D 0 = n ==>
    CL_Env_findQ env' n = SOME c ==>
    (!(cv:CL_ConstantVal) (caps:CL_IndCaps). c = CL_ConstantInfo_indInfo cv caps ==> caps.all = D.names) ==>
    (!(mm:num).
       mm < D.k ==>
       (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
          CL_Env_findQ env' (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) ==>
          caps.all = D.names))
Proof
  rpt strip_tac >>
  `mm = 0` by fs [] >>
  first_x_assum (qspecl_then [`cv`, `caps`] irule) >>
  metis_tac [SOME_11]
QED
