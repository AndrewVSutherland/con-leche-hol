Theory CL3_Model_Inductives_BlockCaps_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_PropWhen
  CLT3_Kernel_Inductives_BlockInstall
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockCapsAt_telescope  Model_Inductives_BlockCaps.lean:31 *)
Theorem CL_Model_blockCapsAt_telescope:
  !(p:CL_BlockShape) (mi:num) (isRec:bool).
    (CL_blockCapsAt p mi isRec).nparams + (CL_blockCapsAt p mi isRec).nIdx =
      p.nP + (CL_List_getD p.members mi CL_instInhabitedMemberShape).nIdx
Proof
  rpt gen_tac >>
  simp [CL_blockCapsAt_def] >>
  rpt CASE_TAC >> simp []
QED
