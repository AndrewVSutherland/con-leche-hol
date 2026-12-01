Theory CL3_Model_Inductives_ContAccRel_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Level CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_FieldTele CLT3_Kernel_Env
  CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit CLT_Rules_Rel CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Model_Currency CLT_Verify_Denote CL3_Model_Inductives_FamilyRun_1 CL3_Model_Inductives_FamilyRun_2
  CL3_Model_Inductives_ContWalk_1 CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3
  CL3_Model_Inductives_ContWalk_4 CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6
  CL3_Model_Inductives_ContWalk_7 CL3_Model_Inductives_ContWalk_8 CL3_Model_Inductives_ContWalk_9
  CL3_Model_Inductives_ContWalk_10 CL3_Model_Inductives_ContWalk_11 CL3_Model_Inductives_ContWalk_12
  CL3_Model_Inductives_ContWalk_13 CL3_Model_Inductives_ContWalk_14 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_NestContInv_1
  CL3_Verify_Inductives_NestContInv_2 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Kernel_CheckerBase_1
  CL3_Model_Inductives_TargetOutIdx_1 CL3_Model_Inductives_TargetOutIdx_2 CL3_Model_Inductives_ContAccRel_1
  CL3_Model_Inductives_ContAccRel_2 CL3_Model_Inductives_ContAccRel_3 CL3_Model_Inductives_ContAccRel_4
  CL3_Model_Inductives_ContAccRel_5 CL3_Model_Inductives_ContAccRel_6 CL3_Model_Inductives_ContAccRel_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.grp_arity  Model_Inductives_ContAccRel.lean:293 *)
Theorem CL_Model_grp_arity:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          ALL_DISTINCT D.names ==>
          LENGTH D.names = D.k ==>
          (!(ctx:CL_NestCtx).
             (!(n:CL_Name). ctx.findQ n = CL_Env_findQ env n) ==>
             (!(hi:num) (us:CL_Level list) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list).
                CL_Model_GrpWf env ctx D hi us ds grp ==>
                (!(psi:CL_Name -> num) (p:CL_Name # CL_Expr).
                   MEM p grp ==>
                   LENGTH ds + LENGTH (FST (CL_Expr_piBinders (SND p))) =
                     LENGTH (D.pars (CL_List_idxOf (FST p) D.names) psi) +
                       LENGTH (D.ids (CL_List_idxOf (FST p) D.names) psi))))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_GrpWf _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_GrpWf_def]) >>
  qpat_x_assum `!q. MEM q grp ==> _` (qspec_then `p` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (strip_assume_tac o CONJUNCT2) >>
  `CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
     SOME (CL_ConstantInfo_indInfo cv caps)` by metis_tac [] >>
  `CL_Model_FormerRead L env mp D mm ty` by metis_tac [CL_Model_familyRead] >>
  qpat_x_assum `CL_Model_FormerRead _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_FormerRead_def]) >>
  qpat_x_assum `!phi. ?ab u. CL_Verify_denote _ _ phi _ _ = _ /\ _`
    (qspec_then `psi` strip_assume_tac) >>
  `CL_List_idxOf (FST p) D.names = mm` by metis_tac [CL_Model_idxOf_member] >>
  fs [CL_NestInstFacts_def] >>
  `LENGTH ds + LENGTH (FST (CL_Expr_piBinders (SND p))) = LENGTH ab`
    by metis_tac [CL_Model_instPis_count_of_read] >>
  fs [LENGTH_APPEND]
QED
