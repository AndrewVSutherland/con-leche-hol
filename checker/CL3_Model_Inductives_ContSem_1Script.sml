Theory CL3_Model_Inductives_ContSem_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Rules_Rel
  CLT_SetTheory_Core CLT_Term_Subst CLT_Term_Syntax CLT_Kernel_Basis_Names CLT_Model_Env_EnvModel CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.ContBlockOk  Model_Inductives_ContSem.lean:43 *)
Definition CL_Model_ContBlockOk_def:
  CL_Model_ContBlockOk (env:CL_Env) (ctx:CL_NestCtx) (D:'V CL_Model_LfpDatum) <=>
    ALL_DISTINCT D.names /\
    (!(mm:num).
       mm < D.k ==>
       (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
          CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) ==>
          caps.all = D.names)) /\
    (!(c:num).
       c < D.k ==>
       (?(nP':num) (L:(CL_ConstantVal # num) list).
          CL_nestContainer ctx (CL_Model_LfpDatum_member D c) = SOME (nP', L) /\
          LENGTH L = D.nctors c /\
          (!(j:num).
             j < LENGTH L ==>
             (?(iT:CL_Name).
                CL_Env_findQ env (D.ctorName c j) =
                  SOME (CL_ConstantInfo_ctorInfo (FST (EL j L)) nP' (SND (EL j L)) iT))))) /\
    (!(c:num).
       c < D.k ==>
       (!(nP':num).
          CL_nestContainer ctx (CL_Model_LfpDatum_member D c) = SOME (nP', []) ==>
          (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
             CL_Env_findQ env (CL_Model_LfpDatum_member D c) = SOME (CL_ConstantInfo_indInfo cv caps) /\
             ALL_DISTINCT cv.levelParams /\
             (!(psi:CL_Name -> num). LENGTH (D.params psi) = nP') /\
             (!(mm:num).
                mm < D.k ==>
                (?(cvm:CL_ConstantVal) (capsm:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
                     SOME (CL_ConstantInfo_indInfo cvm capsm) /\
                   cvm.levelParams = cv.levelParams)))))
End
