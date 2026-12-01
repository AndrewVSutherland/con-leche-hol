Theory CL3_Model_Inductives_BlockRecAssembly_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Term_Syntax
  CLT3_Kernel_Env CLT_Model_Env_EnvModel CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_Verify_Denote_VClosed
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Model_Inductives_BlockRecMem_1
  CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3
  CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Kernel_TypeChecker_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2
  CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_BlockRecAssembly_1
  CL3_Model_Inductives_BlockRecAssembly_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockRecLeafOk  Model_Inductives_BlockRecAssembly.lean:152 *)
Definition CL_Model_BlockRecLeafOk_def:
  CL_Model_BlockRecLeafOk (L:'V CL_SetTheory_ops) (envC:CL_Env) mpC
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (s:(CL_Name -> num) -> num)
    (eqs:(CL_Name -> num) -> CL_Term_Term list) <=>
    (!(psi:CL_Name -> num) (i:num). CL_Term_Term_Closed (CL_Model_blockRecLeafAV mpC envC rs s eqs psi i)) /\
    (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       oEL i rs = SOME r ==>
       (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
          (!(q:CL_Name). MEM q (FST r).levelParams ==> psi1 q = psi2 q) ==>
          CL_Model_blockRecLeafAV mpC envC rs s eqs psi1 i =
            CL_Model_blockRecLeafAV mpC envC rs s eqs psi2 i)) /\
    (!(psi:CL_Name -> num) (i:num).
       i < LENGTH rs ==>
       (!(rho:num -> 'V). CL_Semantics_WellDenoted L rho (CL_Model_blockRecLeafAV mpC envC rs s eqs psi i))) /\
    (!(psi:CL_Name -> num) (rho:num -> 'V).
       CL_Semantics_BlockRecPre L (s psi) (LENGTH rs) (CL_Model_blockRecTyAV mpC envC rs psi) (eqs psi) rho)
End
