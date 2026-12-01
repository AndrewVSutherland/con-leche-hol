Theory CL3_Model_Inductives_TargetNodeCover_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CheckerBase CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote_Lemmas
  CLT_Verify_Shift CLT3_Kernel_Env CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_BlockShape
  CLT_Model_Env_EnvModel CLT_SetTheory_Core CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_Name CLT3_Kernel_ExprOps CLT_Kernel_ExprOps CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4
  CL3_Verify_Inductives_NestNfScope_1 CL3_Verify_Inductives_NestNfScope_2 CL3_Verify_Inductives_NestNfScope_3
  CL3_Verify_Inductives_NestNfScope_4 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_Inductives_PosNodes_1 CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_ContSem_1 CL3_Model_Inductives_ContSem_2
  CL3_Model_Inductives_ContSem_3 CL3_Model_Inductives_ContSem_4 CL3_Model_Inductives_ContSem_5
  CL3_Model_Inductives_DeclBlock_1 CL3_Model_Inductives_DeclBlock_2 CL3_Model_Inductives_DeclBlock_3
  CL3_Model_Inductives_DeclBlock_4 CL3_Model_Inductives_DeclBlock_5 CL3_Model_Inductives_TargetNodeList_1
  CL3_Model_Inductives_TargetNodeList_2 CL3_Model_Inductives_TargetNodeList_3
  CL3_Model_Inductives_TargetNodeList_4 CL3_Model_Inductives_TargetNodeList_5
  CL3_Model_Inductives_TargetNodeList_6 CL3_Model_Inductives_TargetNodeList_8
  CL3_Model_Inductives_TargetNodeList_9 CL3_Model_Inductives_TargetNodeTie_1
  CL3_Model_Inductives_TargetNodeTie_2 CL3_Model_Inductives_TargetNodeCover_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.posNodeOk_ws  Model_Inductives_TargetNodeCover.lean:80 *)
Theorem CL_Model_posNodeOk_ws:
  !(env:CL_Env) (ctx:CL_NestCtx) (ops:CL_CheckerOps_CheckM) (t:CL_PosTree).
    CL_PosNodeOk ops env ctx t ==>
    (!(x:CL_Expr).
       MEM x (CL_PosTree_key t).ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_occ t))) x)
Proof
  simp [CL_PosNodeOk_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.exists_member_of_mem_names  Model_Inductives_TargetNodeCover.lean:87 *)
Theorem CL_Model_exists_member_of_mem_names:
  !(D:'V CL_Model_LfpDatum).
    LENGTH D.names = D.k ==>
    (!(n:CL_Name). MEM n D.names ==> (?(i:num). i < D.k /\ CL_Model_LfpDatum_member D i = n))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  simp [MEM_EL] >> strip_tac >>
  qexists_tac `n'` >>
  fs [CL_Model_LfpDatum_member_def, CL_List_getD_def,
      CL_Option_getD_def, oEL_THM]
QED
