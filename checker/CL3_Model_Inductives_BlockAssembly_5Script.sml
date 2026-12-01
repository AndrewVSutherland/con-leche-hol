Theory CL3_Model_Inductives_BlockAssembly_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude CLT_Kernel_Env
  CLT_Kernel_Name CLT3_Kernel_Inductives_BlockShape CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Model_Inductives_BlockAssembly_1 CL3_Model_Inductives_BlockAssembly_2
  CL3_Model_Inductives_BlockAssembly_3 CL3_Model_Inductives_BlockAssembly_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.find?_none_of_consB  Model_Inductives_BlockAssembly.lean:469 *)
Theorem CL_Model_findQ_none_of_consB:
  !(c:CL_ConstantInfo) (env:CL_Env) (n:CL_Name).
    CL_Env_findQ <| consts := (c :: env.consts) ; tables := env.tables |> n = NONE ==>
    CL_Env_findQ env n = NONE
Proof
  rw [CL_Env_findQ_def, FIND_thm] >> fs [AllCaseEqs()]
QED

(* Lean: ConLeche.Model.blockNIdxs_getD  Model_Inductives_BlockAssembly.lean:479 *)
Theorem CL_Model_blockNIdxs_getD:
  !(q:CL_BlockShape) (j:num).
    j < LENGTH q.members ==>
    CL_List_getD (CL_BlockShape_nIdxs q) j 0 = (CL_List_getD q.members j CL_instInhabitedMemberShape).nIdx
Proof
  simp [CL_BlockShape_nIdxs_def, CL_List_getD_def, oEL_THM] >>
  rw [CL_Option_getD_def, EL_MAP]
QED
