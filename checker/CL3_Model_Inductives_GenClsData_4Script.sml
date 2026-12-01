Theory CL3_Model_Inductives_GenClsData_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_StructParts CLT_Kernel_Name CLT_Kernel_Expr CLT_Kernel_Level
  CLT3_Kernel_Inductives_BlockShape CL3_Model_Inductives_GenClsData_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genLarge_of_ne  Model_Inductives_GenClsData.lean:400 *)
Theorem CL_Model_genLarge_of_ne:
  !(pp:CL_BlockShape) (psi:CL_Name -> num).
    CL_Level_eval psi (CL_structElimLevel pp.elim pp.large) <> 0 ==> pp.large
Proof
  rpt gen_tac >> Cases_on `pp.large` >>
  simp [CL_structElimLevel_def, CL_Level_eval_def]
QED
