Theory CL3_Model_Inductives_PosDerivMono_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Inductives_PosDerivMono_1 CL3_Model_Inductives_PosDerivMono_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.nestContainer_of_find  Model_Inductives_PosDerivMono.lean:155 *)
Theorem CL_Model_nestContainer_of_find:
  !(ctx:CL_NestCtx) (CC:CL_Name) (cv:CL_ConstantVal) (caps:CL_IndCaps).
    ctx.findQ CC = SOME (CL_ConstantInfo_indInfo cv caps) ==>
    (?(nP:num) (L:(CL_ConstantVal # num) list). CL_nestContainer ctx CC = SOME (nP, L))
Proof
  rpt strip_tac >> simp [CL_nestContainer_def] >>
  rpt BasicProvers.TOP_CASE_TAC >> simp []
QED
