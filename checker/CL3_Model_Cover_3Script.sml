Theory CL3_Model_Cover_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CL_Kernel_Name_1 CL3_Model_Cover_1 CL3_Model_Cover_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.filter_not_mem_self  Model_Cover.lean:561 *)
Theorem CL_Model_filter_not_mem_self:
  !(n:CL_Name). FILTER (\(x:CL_Name). ~MEM x [n]) [n] = []
Proof
  simp [FILTER]
QED
