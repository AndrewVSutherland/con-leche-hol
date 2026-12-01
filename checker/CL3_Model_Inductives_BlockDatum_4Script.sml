Theory CL3_Model_Inductives_BlockDatum_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Name CLT3_Kernel_Inductives_BlockInstall CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT3_Kernel_Inductives_BlockShape CL3_Model_Inductives_BlockCover_2 CL3_Model_Inductives_BlockCover_3
  CL3_Model_Inductives_BlockCover_4 CL3_Model_Inductives_BlockCover_5 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4
  CL3_Model_Cover_5 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3 CL3_Model_Inductives_BlockStageCtors_4
  CL3_Model_Inductives_BlockAssembly_1 CL3_Model_Inductives_BlockAssembly_2
  CL3_Model_Inductives_BlockAssembly_3 CL3_Model_Inductives_BlockAssembly_4
  CL3_Model_Inductives_BlockAssembly_5 CL3_Model_Inductives_BlockAssembly_6
  CL3_Model_Inductives_BlockAssembly_7 CL3_Model_Inductives_BlockAssembly_8
  CL3_Model_Inductives_BlockAssembly_9 CL3_Model_Inductives_BlockDatum_1 CL3_Model_Inductives_BlockDatum_2
  CL3_Model_Inductives_BlockDatum_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.lfpCover_formers  Model_Inductives_BlockDatum.lean:311 *)
Theorem CL_Model_lfpCover_formers:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(envI:CL_Env) (q:CL_BlockShape) (isRec:bool) (dcl:CL_ConstantVal list).
          envI = CL_consBlockInds q isRec dcl 0 env ==>
          (!(mpX:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             CL_Model_EnvModel L envI (FST mpX) /\ CL_Model_EnvModelM L envI (FST mpX) (SND mpX) ==>
             (!(cvTb:CL_ConstantVal). MEM cvTb dcl ==> CL_Env_findQ env cvTb.name = NONE) ==>
             (!(n:CL_Name).
                (!(cvTb:CL_ConstantVal). MEM cvTb dcl ==> n <> cvTb.name) ==> FST mpX n = FST mp n) ==>
             (!(names:CL_Name list).
                (!(cvTb:CL_ConstantVal). MEM cvTb dcl ==> MEM cvTb.name names) ==>
                (!(n:CL_Name). MEM n names ==> CL_Env_findQ env n = NONE) ==>
                CL_Model_LfpCover L env (SND mp) [] ==>
                (?(mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
                   (CL_Model_EnvModel L envI (FST mk) /\ CL_Model_EnvModelM L envI (FST mk) (SND mk)) /\
                   FST mk = FST mpX /\
                   SND mk = SND mp /\
                   CL_Model_LfpCover L envI (SND mk) names)))))
Proof
  rpt strip_tac
  >> qspecl_then [`q`, `isRec`, `dcl`, `0`, `env`] strip_assume_tac
       CL_Model_consBlockInds_consts
  >> `!c. MEM c new ==> CL_Env_findQ env (CL_ConstantInfo_name c) = NONE` by
       (rpt strip_tac
        >> qpat_x_assum `!c. MEM c new ==> _` (drule_then strip_assume_tac)
        >> gvs [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def])
  >> qspec_then `L` mp_tac CL_Model_lfpCover_append
  >> impl_tac >- (first_assum ACCEPT_TAC)
  >> disch_then (qspecl_then [`env`, `envI`, `new`, `mp`] mp_tac)
  >> impl_tac >- simp []
  >> disch_then (qspec_then `mpX` mp_tac)
  >> impl_tac >- simp []
  >> disch_then (qspecl_then [`[]`, `names`] mp_tac)
  >> `envI.consts = new ++ env.consts` by metis_tac []
  >> `envI.tables = env.tables` by metis_tac [CL_Model_consBlockInds_tables]
  >> impl_tac >- (first_assum ACCEPT_TAC)
  >> impl_tac >- (first_assum ACCEPT_TAC)
  >> impl_tac >-
       (rpt strip_tac
        >> qspecl_then [`new`, `env`] mp_tac CL_Model_findQ_append_of_fresh
        >> simp []
        >> disch_then (qspecl_then [`n`, `ci`] mp_tac)
        >> simp [CL_Env_findQ_def])
  >> impl_tac >-
       (rpt strip_tac
        >> first_x_assum irule
        >> metis_tac [optionTheory.IS_SOME_EXISTS, optionTheory.NOT_NONE_SOME])
  >> simp []
  >> impl_tac >-
       (rpt strip_tac
        >> qpat_x_assum `!c. MEM c new ==> ?cv. _` (drule_then strip_assume_tac)
        >> gvs [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def])
  >> impl_tac >-
       (rpt strip_tac
        >> qpat_x_assum `!c. MEM c new ==> ?cv. _` (drule_then strip_assume_tac)
        >> gvs [CL_Model_ctorEntry_def])
  >> metis_tac []
QED

(* Lean: ConLeche.Model.blockMembers_read  Model_Inductives_BlockDatum.lean:352 *)
Theorem CL_Model_blockMembers_read:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(q:CL_BlockShape) (pk:num -> CL_Model_BlockMemberPick) (uOf:num -> (CL_Name -> num) -> num) (ppsOf:num -> (CL_Name -> num) -> CL_Term_Term list) (formers:CL_ConstantVal list).
       CL_Model_BlockNamesOk (CL_Model_blockDataOf L q pk uOf ppsOf) formers ==>
       (!(m:num) (cvTa:CL_ConstantVal).
          oEL m formers = SOME cvTa ==> (CL_Model_blockDataOf L q pk uOf ppsOf).telescope m = SOME cvTa) ==>
       MAP (\(x:CL_MemberShape). x.cvT) q.members = formers)
Proof
  simp [CL_Model_BlockNamesOk_def, CL_Model_blockDataOf_def,
        CL_Model_BlockData_withPhi_def, CL_Model_blockDataPre_def, CL_BlockShape_k_def]
  >> rpt strip_tac
  >> rw [LIST_EQ_REWRITE, LENGTH_MAP, EL_MAP]
  >> `x < LENGTH formers` by decide_tac
  >> first_x_assum (qspecl_then [`x`, `EL x formers`] mp_tac)
  >> simp [oEL_THM]
QED
