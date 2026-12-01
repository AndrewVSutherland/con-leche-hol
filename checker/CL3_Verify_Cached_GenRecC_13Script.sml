Theory CL3_Verify_Cached_GenRecC_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Kernel_Inductives_RecCheck CL3_Verify_Cached_TargetRecC_1 CL3_Verify_Cached_TargetRecC_2
  CL3_Verify_Cached_TargetRecC_3 CL3_Verify_Cached_TargetRecC_4 CL3_Verify_Cached_TargetRecC_5
  CL3_Verify_Cached_TargetRecC_6 CL3_Verify_Cached_TargetRecC_7 CL3_Verify_Cached_TargetRecC_8
  CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2 CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4
  CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6 CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8
  CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2 CL3_Verify_Cached_GenRecC_3
  CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5 CL3_Verify_Cached_GenRecC_6
  CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8 CL3_Verify_Cached_GenRecC_9
  CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11 CL3_Verify_Cached_GenRecC_12
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.targetMajScoped_getD  Verify_Cached_GenRecC.lean:424 *)
Theorem CL_Cached_targetMajScoped_getD:
  !(l:CL_TargetMajor list).
    CL_Cached_ListAll CL_Cached_TargetMajScoped l ==>
    (!(i:num). CL_Cached_TargetMajScoped (CL_List_getD l i CL_instInhabitedTargetMajor))
Proof
  simp [CL_Cached_ListAll_def] >> rpt strip_tac >>
  Cases_on `i < LENGTH l` >> simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def]
  >- metis_tac [MEM_EL]
  >> simp [CL_Cached_TargetMajScoped_def, CL_instInhabitedTargetMajor_def]
QED
