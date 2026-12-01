Theory CL3_Model_Inductives_TargetNodeCover_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CheckerBase CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote_Lemmas
  CLT_Verify_Shift CLT3_Kernel_Env CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_BlockShape
  CLT_Model_Env_EnvModel CLT_SetTheory_Core CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_Name CLT_Kernel_Basis_Names CLT3_Kernel_ExprOps CL_Kernel_Name_1
  CLT_Kernel_ExprOps CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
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
  CL3_Model_Inductives_TargetNodeTie_2 CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_PosDerivMono_1 CL3_Model_Inductives_PosDerivMono_2
  CL3_Model_Inductives_PosDerivMono_3 CL3_Model_Inductives_PosDerivMono_4 CL3_Model_Inductives_PosDerivMono_5
  CL3_Model_Inductives_PosDerivMono_6 CL3_Model_Inductives_PosDerivMono_7 CL3_Model_Inductives_PosDerivMono_8
  CL3_Model_Inductives_PosDerivMono_9 CL3_Model_Inductives_PosDerivMono_10 CL3_Model_Inductives_PosDerivMono_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.posNodeOk_blk  Model_Inductives_TargetNodeCover.lean:42 *)
Theorem CL_Model_posNodeOk_blk:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mk) /\ CL_Model_EnvModelM L env (FST mk) (SND mk) ==>
       (!(ctx:CL_NestCtx) (ops:CL_CheckerOps_CheckM).
          CL_Model_ContCover L env (SND mk) ctx ==>
          (!(t:CL_PosTree).
             CL_PosNodeOk ops env ctx t ==>
             (!(n:CL_Name).
                MEM n (MAP (\(x:CL_Name # CL_Expr). FST x) (CL_PosTree_grp t)) ==>
                (?(D:'V CL_Model_LfpDatum).
                   MEM D (SND mk) /\ MEM (CL_PosTree_key t).cname D.names /\ MEM n D.names)))))
Proof
  rpt strip_tac
  >> qpat_x_assum `CL_PosNodeOk _ _ _ _`
       (fn th => MAP_EVERY assume_tac
          (List.take (CONJUNCTS (REWRITE_RULE [CL_PosNodeOk_def] th), 2)))
  >> drule CL_Model_posD_frame_inv
  >> Cases_on `CL_PosTree_grp t`
  >- fs []
  >> rename1 `CL_PosTree_grp t = p0::ps`
  >> simp [CL_List_headD_def]
  >> strip_tac
  >> qpat_x_assum `!p. p = p0 \/ MEM p ps ==> ?nI. _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [] o Q.SPEC `p0`)
  >> drule CL_nestInstType_inv
  >> simp []
  >> strip_tac
  >> qpat_x_assum `CL_Model_ContCover _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Model_ContCover_def])
  >> `CL_Env_findQ env (FST p0) = SOME (CL_ConstantInfo_indInfo cvC caps)` by metis_tac []
  >> qpat_x_assum `!n cv caps. CL_Env_findQ env n = _ ==> _`
       (mp_tac o Q.SPECL [`FST (p0:CL_Name # CL_Expr)`, `cvC`, `caps`])
  >> simp []
  >> strip_tac
  >> `LENGTH D.names = D.k` by
       (mp_tac (Q.SPEC `L` CL_Model_lfp_namesLen)
        >> simp []
        >> disch_then (mp_tac o Q.SPECL [`env`, `mk`])
        >> simp [])
  >> `CL_nestBlockOf ctx (FST p0) = D.names` by
       (rw [CL_nestBlockOf_def]
        >> `CL_Model_ContBlockOk env ctx D` by metis_tac []
        >> fs [CL_Model_ContBlockOk_def]
        >> metis_tac [])
  >> `MEM (FST p0) D.names` by
       (qpat_x_assum `CL_Model_LfpDatum_member D mm = FST p0` (SUBST1_TAC o SYM)
        >> simp [CL_Model_LfpDatum_member_def, CL_List_getD_def, oEL_THM,
                 CL_Option_getD_def, EL_MEM])
  >> `!x. MEM x (MAP (\p. FST p) (p0::ps)) ==> MEM x D.names` by
       (simp [MEM_MAP] >> metis_tac [])
  >> metis_tac []
QED
