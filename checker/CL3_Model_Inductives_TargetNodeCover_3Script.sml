Theory CL3_Model_Inductives_TargetNodeCover_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CheckerBase CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote_Lemmas
  CLT_Verify_Shift CLT3_Kernel_Env CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_BlockShape
  CLT_Model_Env_EnvModel CLT_SetTheory_Core CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CL_Verify_Denote_1 CL_Verify_Denote_Lemmas_1 CLT_Verify_Level CLT_Kernel_ExprOps
  CLT_Verify_Denote CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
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
  CL3_Model_Inductives_TargetNodeTie_2 CL3_Semantics_Inductives_BlockConsFind_1
  CL3_Model_Inductives_PosDerivMono_1 CL3_Model_Inductives_PosDerivMono_2 CL3_Model_Inductives_PosDerivMono_3
  CL3_Model_Inductives_PosDerivMono_4 CL3_Model_Inductives_PosDerivMono_5 CL3_Model_Inductives_PosDerivMono_6
  CL3_Model_Inductives_PosDerivMono_7 CL3_Model_Inductives_PosDerivMono_8 CL3_Model_Inductives_PosDerivMono_9
  CL3_Model_Inductives_PosDerivMono_10 CL3_Model_Inductives_PosDerivMono_11 CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2 CL3_Model_Inductives_TargetNodeRb_1
  CL3_Model_Inductives_TargetNodeCover_1 CL3_Model_Inductives_TargetNodeCover_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blk_lps_envC  Model_Inductives_TargetNodeCover.lean:95 *)
Theorem CL_Model_blk_lps_envC:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envI:CL_Env) (envC:CL_Env) (mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envI (FST mk) /\ CL_Model_EnvModelM L envI (FST mk) (SND mk) ==>
       (!(mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
          (!(ctx:CL_NestCtx).
             CL_Model_ContCover L envI (SND mk) ctx ==>
             (!(D:'V CL_Model_LfpDatum). MEM D (SND mk) ==> MEM D (SND mpC)) ==>
             (!(nP:num) (memberCtors:(CL_Name # (CL_ConstantVal # num) list) list).
                envC = CL_consBlockCtors nP memberCtors envI ==>
                (!(D:'V CL_Model_LfpDatum).
                   MEM D (SND mk) ==>
                   (?(lps:CL_Name list).
                      !(i:num).
                        i < D.k ==>
                        (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                           CL_Env_findQ envC (CL_Model_LfpDatum_member D i) =
                             SOME (CL_ConstantInfo_indInfo cv caps) /\
                           CL_Env_findQ envI (CL_Model_LfpDatum_member D i) =
                             SOME (CL_ConstantInfo_indInfo cv caps) /\
                           cv.levelParams = lps)))))))
Proof
  rpt strip_tac >> gvs [] >>
  Cases_on `D.k = 0` >- (qexists_tac `[]` >> simp []) >>
  `MEM D (SND mpC)` by
    (qpat_assum `!B. MEM B (SND mk) ==> _` (qspec_then `D` mp_tac) >> simp []) >>
  `CL_Model_LfpStored L (CL_consBlockCtors nP memberCtors envI) D` by
    (qpat_x_assum `CL_Model_EnvModelM L (CL_consBlockCtors _ _ _) _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Model_EnvModelM_def]) >>
     qpat_x_assum `!B. MEM B (SND mpC) ==> CL_Model_LfpClause _ _ _ /\ _`
       (qspec_then `D` mp_tac) >> simp []) >>
  `!i. i < D.k ==> ?cv caps.
      CL_Env_findQ (CL_consBlockCtors nP memberCtors envI)
        (CL_Model_LfpDatum_member D i) = SOME (CL_ConstantInfo_indInfo cv caps)` by
    fs [CL_Model_LfpStored_def] >>
  `0 < D.k` by decide_tac >>
  qpat_assum `!i. i < D.k ==> _` (qspec_then `0` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then strip_assume_tac >>
  imp_res_tac CL_Semantics_consBlockCtors_findQ_indInfo >>
  `ctx.findQ (CL_Model_LfpDatum_member D 0) =
      SOME (CL_ConstantInfo_indInfo cv caps)` by
    fs [CL_Model_ContCover_def] >>
  drule CL_Model_nestContainer_of_find >> strip_tac >>
  `CL_Model_EnvModel L envI (FST mk) /\
   CL_Model_EnvModelM L envI (FST mk) (SND mk)` by simp [] >>
  drule_all_then (qx_choose_then `lps` (assume_tac o CONJUNCT1))
    CL_Model_contBlock_facts >>
  qexists_tac `lps` >> rpt strip_tac >>
  qpat_x_assum `!j. j < D.k ==> ?cv caps. CL_Env_findQ
    (CL_consBlockCtors _ _ _) _ = _` (qspec_then `i`
      (fn th => first_assum (strip_assume_tac o MP th))) >>
  imp_res_tac CL_Semantics_consBlockCtors_findQ_indInfo >>
  qpat_x_assum `!j. j < D.k ==> ?cv caps. _ /\ _` (qspec_then `i`
    (fn th => first_assum (strip_assume_tac o MP th))) >>
  gvs [] >>
  qpat_assum `CL_Env_findQ (CL_consBlockCtors _ _ _)
      (CL_Model_LfpDatum_member D i) = SOME (CL_ConstantInfo_indInfo _ _)`
    (fn th => MAP_EVERY EXISTS_TAC (#2 (strip_comb (rand (rand (concl th)))))) >>
  simp []
QED

(* Lean: ConLeche.Model.posNodeOk_lps  Model_Inductives_TargetNodeCover.lean:122 *)
Theorem CL_Model_posNodeOk_lps:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envI:CL_Env) (envC:CL_Env) (mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envI (FST mk) /\ CL_Model_EnvModelM L envI (FST mk) (SND mk) ==>
       (!(mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
          (!(ctx:CL_NestCtx) (ops:CL_CheckerOps_CheckM).
             CL_Model_ContCover L envI (SND mk) ctx ==>
             (!(D:'V CL_Model_LfpDatum). MEM D (SND mk) ==> MEM D (SND mpC)) ==>
             (!(nP:num) (memberCtors:(CL_Name # (CL_ConstantVal # num) list) list).
                envC = CL_consBlockCtors nP memberCtors envI ==>
                (!(t:CL_PosTree).
                   CL_PosNodeOk ops envI ctx t ==>
                   (!(n:CL_Name).
                      MEM n (MAP (\(x:CL_Name # CL_Expr). FST x) (CL_PosTree_grp t)) ==>
                      CL_Model_lpsOf envC (CL_PosTree_key t).cname = CL_Model_lpsOf envC n))))))
Proof
  rpt strip_tac >>
  `CL_Model_EnvModel L envI (FST mk) /\
   CL_Model_EnvModelM L envI (FST mk) (SND mk)` by simp [] >>
  `CL_Model_EnvModel L envC (FST mpC) /\
   CL_Model_EnvModelM L envC (FST mpC) (SND mpC)` by simp [] >>
  drule_all CL_Model_posNodeOk_blk >> strip_tac >>
  drule_all CL_Model_lfp_namesLen >> strip_tac >>
  drule_all CL_Model_blk_lps_envC >> strip_tac >>
  `?i. i < D.k /\ CL_Model_LfpDatum_member D i = (CL_PosTree_key t).cname` by
    metis_tac [CL_Model_exists_member_of_mem_names] >>
  `?j. j < D.k /\ CL_Model_LfpDatum_member D j = n` by
    metis_tac [CL_Model_exists_member_of_mem_names] >>
  qpat_assum `!z. z < D.k ==> ?cv caps. _` (qspec_then `i`
    (fn th => first_assum (strip_assume_tac o MP th))) >>
  qpat_assum `!z. z < D.k ==> ?cv caps. _` (qspec_then `j`
    (fn th => first_assum (strip_assume_tac o MP th))) >>
  gvs [] >>
  simp [CL_Model_lpsOf_def, CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.Model.nodeHolesRead_nil  Model_Inductives_TargetNodeCover.lean:145 *)
Theorem CL_Model_nodeHolesRead_nil:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(ctx:CL_NestCtx).
          LENGTH ctx.params = ctx.nP /\
          (!(i:num) (x:CL_Expr). oEL i ctx.params = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar i ty)) ==>
          (!(x:CL_Expr). MEM x ctx.params ==> CL_ScB ctx.nP x) ==>
          (!(n:CL_Name).
             MEM n ctx.names ==>
             (?(ci:CL_ConstantInfo).
                CL_Env_findQ envC n = SOME ci /\
                LENGTH ctx.lps = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams)) ==>
          CL_Model_NodeHolesRead (FST mpC) envC ctx []))
Proof
  rpt strip_tac >>
  simp [CL_Model_NodeHolesRead_def, CL_ProgScB_def] >>
  rpt strip_tac >>
  simp [CL_Model_nodeImg_def] >>
  IF_CASES_TAC >- simp [CL_Verify_denote_fvar] >>
  `i - ctx.nP < LENGTH ctx.names` by
    (fs [CL_NestCtx_hiAt_def] >> decide_tac) >>
  `ctx.nP <= i` by decide_tac >>
  simp [CL_nestHoleImg_def, CL_Option_getD_def] >>
  qabbrev_tac `nn = CL_List_getD ctx.names (i - ctx.nP) CL_Name_anonymous` >>
  `MEM nn ctx.names` by
    (simp [Abbr `nn`, CL_List_getD_def, oEL_THM, CL_Option_getD_def, MEM_EL] >>
     qexists_tac `i - ctx.nP` >> simp []) >>
  qpat_x_assum `!n. MEM n ctx.names ==> _` drule >> strip_tac >>
  `CL_Verify_DenoteSpine (FST mpC) envC psi d ctx.params
      (MAP (\k. CL_Term_Term_bvar (d - 1 - k)) (COUNT_LIST (LENGTH ctx.params)))` by
    (let val sp = Q.SPECL [`ee`,`pp`,`aa`,`dd`,`xs`,`0`]
                    CL_Model_denoteSpine_fvars
     in irule (SIMP_RULE bool_ss [ADD_CLAUSES] sp) >> first_assum ACCEPT_TAC end) >>
  `CL_Verify_denote (FST mpC) envC psi d (CL_Expr_const nn (MAP CL_Level_param ctx.lps)) =
   SOME (FST mpC nn (CL_Level_substFn psi
     (CL_ConstantInfo_toConstantVal ci).levelParams (MAP CL_Level_param ctx.lps)))` by
    (irule CL_Verify_denote_const >> simp []) >>
  drule_all_then (fn th => EXISTS_TAC (rand (rand (concl th))) >> ACCEPT_TAC th)
    CL_Verify_denote_mkAppN
QED
