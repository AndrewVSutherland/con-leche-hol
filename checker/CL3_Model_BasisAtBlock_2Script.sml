Theory CL3_Model_BasisAtBlock_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_PropWhen CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_CoreDefs
  CLT_Kernel_CoreDefs CLT_Semantics_Interp CLT3_Kernel_Inductives_StructParts CLT_Semantics_Tower_TowerKit
  CLT_Kernel_ExprOps CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_BasisRename_1 CL3_Model_BasisRename_2 CL3_Model_BasisRename_3
  CL3_Model_BasisRename_4 CL3_Model_BasisRename_5 CL3_Model_BasisRename_6 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_PinRen_1 CL3_Verify_PinRen_2
  CL3_Verify_PinRen_3 CL3_Model_BasisAtBlock_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.lfp_keep  Model_BasisAtBlock.lean:221 *)
Theorem CL_Model_lfp_keep:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env':CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Verify_CopyEnv env env' ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(mm:num).
             mm < D.k ==>
             CL_Env_findQ env' (CL_Model_LfpDatum_member D mm) =
               CL_Env_findQ env (CL_Model_LfpDatum_member D mm)) ==>
          (!(c:num).
             c < D.N ==>
             (!(j:num).
                j < D.nctors c ==> CL_Env_findQ env' (D.ctorName c j) = CL_Env_findQ env (D.ctorName c j))) ==>
          CL_Model_LfpClause L (CL_Model_renAcval (FST mp) env env') D /\
          CL_Model_LfpStored L env' D /\
          CL_Model_LfpReads L (CL_Model_renAcval (FST mp) env env') env' D /\
          CL_Model_LfpCtorReads L (CL_Model_renAcval (FST mp) env env') env' D /\
          CL_Model_LfpCaps L env' D))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >> disch_tac >> gen_tac >> rpt disch_tac >>
  ‘!phi d e. CL_Verify_denote (CL_Model_renAcval (FST mp) env env') env' phi d e =
             CL_Verify_denote (FST mp) env phi d e’ by
    (irule CL_Model_denote_ren >> fs [CL_Model_EnvModel_def]) >>
  ‘CL_Model_LfpClause L (FST mp) D /\
   CL_Model_LfpStored L env D /\
   CL_Model_LfpReads L (FST mp) env D /\
   CL_Model_LfpCtorReads L (FST mp) env D /\
   CL_Model_LfpCaps L env D’ by
    (fs [CL_Model_EnvModelM_def] >> metis_tac []) >>
  ‘D.k <= D.N’ by fs [CL_Model_LfpClause_def] >>
  ‘!c j. c < D.k ==> j < D.nctors c ==>
         CL_Env_findQ env' (D.ctorName c j) = CL_Env_findQ env (D.ctorName c j)’ by
    metis_tac [LESS_LESS_EQ_TRANS] >>
  rpt conj_tac
  >- (irule CL_Model_LfpClause_congr >>
      metis_tac [CL_Model_renAcval_same])
  >- (fs [CL_Model_LfpStored_def] >> metis_tac [])
  >- (fs [CL_Model_LfpReads_def] >> metis_tac [])
  >- (fs [CL_Model_LfpCtorReads_def] >> metis_tac [])
  >- (fs [CL_Model_LfpCaps_def] >> metis_tac [])
QED
