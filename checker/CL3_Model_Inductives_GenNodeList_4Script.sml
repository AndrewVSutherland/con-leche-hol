Theory CL3_Model_Inductives_GenNodeList_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_ExprOps CLT3_Kernel_FEnv
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Basis_Names CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name
  CLT_Verify_EnvWF CLT_Kernel_CoreDefs CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Inductives_GenRec CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Kernel_Inductives_BlockShape_1
  CL3_Model_Inductives_TargetRuleData_1 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_Inductives_PosNodes_1 CL3_Verify_Inductives_PosDerivFun_1
  CL3_Verify_Inductives_PosDerivFun_2 CL3_Verify_Inductives_PosDerivFun_3 CL3_Model_Inductives_TargetNodeRb_1
  CL3_Model_Inductives_TargetNodeSem_1 CL3_Model_Inductives_TargetNodeSem_2
  CL3_Model_Inductives_TargetNodeSem_3 CL3_Model_Inductives_PosDerivNodes_1
  CL3_Model_Inductives_PosDerivNodes_2 CL3_Model_Inductives_PosDerivNodes_3
  CL3_Model_Inductives_PosDerivNodes_4 CL3_Model_Inductives_PosDerivNodes_5 CL3_Model_Cover_1 CL3_Model_Cover_2
  CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockAbsRead_1
  CL3_Model_Inductives_BlockPosRun_1 CL3_Model_Inductives_BlockPosRun_2 CL3_Model_Inductives_BlockPosRun_3
  CL3_Model_Inductives_BlockPosRun_4 CL3_Model_Inductives_BlockPosRun_5 CL3_Model_Inductives_BlockPosRun_6
  CL3_Model_Inductives_BlockPosRun_7 CL3_Model_Inductives_DeclBlock_1 CL3_Model_Inductives_DeclBlock_2
  CL3_Model_Inductives_DeclBlock_3 CL3_Model_Inductives_DeclBlock_4 CL3_Model_Inductives_DeclBlock_5
  CL3_Verify_Inductives_PositivityInv_1 CL3_Verify_Inductives_PositivityInv_2
  CL3_Verify_Inductives_PositivityInv_3 CL3_Kernel_Inductives_BlockInstall_1 CL3_Model_Inductives_GenNodeList_1
  CL3_Model_Inductives_GenNodeList_2 CL3_Model_Inductives_GenNodeList_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem scoped_pre_length[local]:
  !g. CL_ClassGenScoped g ==> LENGTH g.pre = g.nP + LENGTH g.slots
Proof
  rpt strip_tac >>
  drule CL_ClassGen_prefixBinders_scoped >>
  disch_then (qspec_then `g.pre` mp_tac) >>
  fs [CL_ClassGenScoped_def]
QED

(* Lean: ConLeche.Model.genRec_at  Model_Inductives_GenNodeList.lean:211 *)
Theorem CL_Model_genRec_at:
  !(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) ==>
    !(c:num).
      c < LENGTH (CL_tgtRs out) ==>
      CL_Model_tgtRP p c = LENGTH (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) /\
      CL_BlockShape_rulePrefixAt p c = LENGTH (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) /\
      LENGTH (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) = p.nP + LENGTH ((FST (SND R)).slots) /\
      (!(m:num).
         (CL_Model_tgtMajor out c).member = SOME m ==>
         CL_BlockShape_recTgtAt p c = m /\
         oEL m (CL_BlockShape_memberCtors p) = SOME (CL_Model_tgtMajor out c).ctors /\
         CL_List_findIdxQ (\(x:CL_Name). x = (CL_Model_tgtMajor out c).ind) (CL_BlockShape_memberNames p) = SOME m /\
         (CL_Model_tgtMajor out c).lvls = MAP CL_Level_param (CL_BlockShape_lps p) /\
         (CL_Model_tgtMajor out c).ds = TAKE p.nP ((FST (SND (SND R))).params) /\
         (CL_Model_tgtMajor out c).nPc = p.nP)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >>
  simp [CL_tgtRs_def] >> strip_tac >>
  drule (Q.SPECL [`FF`, `env1`, `envC`, `p`, `nb`, `pos`, `block`, `out`, `R`]
         CL_Model_genOut_cls) >>
  disch_then (qspec_then `c` mp_tac) >> simp [] >> strip_tac >>
  drule scoped_pre_length >>
  simp [CL_GenRecRun_g_def, CL_genRecGen_def] >> strip_tac >>
  fs [CL_ClassRecTyRun_def, CL_GenRecRun_g_def, CL_genRecGen_def,
      CL_List_getD_def, CL_Option_getD_def] >>
  simp [CL_Model_tgtRP_def, CL_BlockShape_rulePrefixAt_def,
        CL_BlockShape_recTgtAt_def, CL_Model_tgtMajor_def,
        CL_List_getD_def, CL_Option_getD_def] >>
  rpt strip_tac >>
  drule (MP (Q.SPECL [`CL_CheckMode_verified`, `FF`, `CL_mkFEnv envC`]
                  CL_ClassMajorRun_member_of)
            (Q.SPEC `envC` (GEN_ALL CL_FEnv_ok_mkFEnv))) >>
  simp [CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.genMs_pfvs_len  Model_Inductives_GenNodeList.lean:248 *)
Theorem CL_Model_genMs_pfvs_len:
  !(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) ==>
    !(t:num). LENGTH ((CL_List_getD (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) t CL_instInhabitedTargetMajor).pfvs) <= p.nP
Proof
  rpt strip_tac >>
  `CL_FEnv_ok (CL_mkFEnv env1)` by simp [CL_FEnv_ok_mkFEnv] >>
  mp_tac (Q.SPECL [`CL_CheckMode_verified`, `FF`, `CL_mkFEnv env1`,
                   `env1`, `CL_mkFEnv envC`, `p`, `nb`, `pos`, `block`, `out`, `R`]
                  CL_GenRecRun_majors) >>
  simp [] >> strip_tac >>
  qpat_x_assum `CL_GenRecRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_GenRecRun_def]) >>
  drule CL_classesNfs_run >> strip_tac >>
  fs [CL_ClassGenScoped_def, CL_GenRecRun_g_def, CL_genRecGen_def] >>
  qabbrev_tac `ms = FST (SND (SND (SND (SND (SND (SND (SND R)))))) )` >>
  qabbrev_tac `ms0 = FST (SND (SND (SND (SND (SND R)))) )` >>
  qabbrev_tac `keys = FST (SND (SND (SND (SND R))) )` >>
  Cases_on `oEL t ms` >>
  simp [CL_List_getD_def, CL_Option_getD_def, CL_instInhabitedTargetMajor_def] >>
  `t < LENGTH ms` by fs [oEL_EQ_EL] >>
  `oEL t ms0 = SOME (EL t ms0)` by simp [oEL_THM] >>
  `oEL t keys = SOME (EL t keys)` by simp [oEL_THM] >>
  qpat_x_assum `!i M0. oEL i ms0 = SOME M0 ==> _`
    (qspecl_then [`t`, `EL t ms0`] mp_tac) >>
  simp [] >> strip_tac >>
  qpat_x_assum `!i key. oEL i keys = SOME key ==> _`
    (qspecl_then [`t`, `EL t keys`] mp_tac) >>
  simp [] >> strip_tac >>
  fs [] >>
  drule (MP (Q.SPECL [`CL_CheckMode_verified`, `FF`, `CL_mkFEnv envC`]
                  CL_ClassMajorRun_pfvs_eq)
            (Q.SPEC `envC` (GEN_ALL CL_FEnv_ok_mkFEnv))) >> simp []
QED
