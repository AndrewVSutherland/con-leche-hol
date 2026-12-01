Theory CL3_Model_Inductives_GenNodeList_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Level CLT_Kernel_Expr CLT_Kernel_Name
  CLT3_Kernel_Env CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Basis_Names
  CLT3_Kernel_Inductives_ClassRead CLT_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Kernel_ExprOps CLT_Kernel_Env
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_GenRecRun_1
  CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4
  CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7
  CL3_Verify_Inductives_GenRecRun_8 CL3_Kernel_CheckerBase_1 CL3_Verify_Inductives_RecCheckRun_1
  CL3_Verify_Inductives_RecCheckRun_2 CL3_Model_Inductives_GenNodeList_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.ClassMajorRun.member_of  Model_Inductives_GenNodeList.lean:195 *)
Theorem CL_ClassMajorRun_member_of:
  !(mode:CL_CheckMode) (FF:num) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (pfvs:CL_Expr list) (key:CL_ClassKey) (M:CL_TargetMajor) CC.
       CL_ClassMajorRun mode FF fe p pfvs key M CC ==>
       (!(m:num).
          M.member = SOME m ==>
          CL_List_findIdxQ (\(x:CL_Name). x = M.ind) (CL_BlockShape_memberNames p) = SOME m /\
          oEL m (CL_BlockShape_memberCtors p) = SOME M.ctors /\
          M.lvls = MAP CL_Level_param (CL_BlockShape_lps p) /\
          M.ds = TAKE p.nP pfvs /\
          M.nPc = p.nP /\
          M.pfvs = pfvs /\
          (?(ms:CL_MemberShape). oEL m p.members = SOME ms /\ M.nIdx = ms.nIdx)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  fs [CL_ClassMajorRun_def] >>
  drule CL_targetMajorOf_run >> strip_tac >>
  qpat_x_assum `CL_TargetMajorRun _ _ _ _ _ _ _` mp_tac >>
  simp [Once CL_TargetMajorRun_cases] >> strip_tac >> gvs [] >>
  gvs [CL_BlockShape_memberCtors_def, oEL_THM, EL_MAP]
QED
