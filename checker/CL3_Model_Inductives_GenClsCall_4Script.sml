Theory CL3_Model_Inductives_GenClsCall_4
Ancestors
  CLT_Prelude list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Expr CLT_Kernel_CoreDefs CLT_Kernel_Name CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_RecCheck CL_Verify_Denote_IndFrame_1 CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT_Semantics_WellDenoted CL_Verify_Denote_ErasedEq_1 CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core
  CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CL_Verify_Subst_1 CLT_Kernel_ExprOps CLT_Verify_Denote
  CLT3_Kernel_Error CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CL_SetTheory_Derive_TypeU_1
  CLT3_Kernel_Inductives_ClassRead CL_Semantics_Interp_1 CLT_Kernel_Level CLT_Verify_Shift CLT_Model_Currency
  CLT_SetTheory_Derive_TypeU CL_SetTheory_Derive_Pt_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Model_Inductives_GenClsSem_1 CL3_Model_Inductives_GenClsSem_2
  CL3_Model_Inductives_GenClsSem_3 CL3_Model_Inductives_GenClsSem_4 CL3_Model_Inductives_GenClsSem_5
  CL3_Model_Inductives_GenClsSem_6 CL3_Model_Inductives_GenClsSem_7 CL3_Model_Inductives_GenClsSem_8
  CL3_Model_Inductives_GenClsSem_9 CL3_Model_Inductives_GenClsSem_10 CL3_Model_Inductives_GenClsSem_11
  CL3_Model_Inductives_GenClsSem_12 CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Inductives_BlockRecMem_1
  CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Model_Inductives_GenRecAssembly_1
  CL3_Model_Inductives_GenRecAssembly_2 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Inductives_GenClsFrame_1 CL3_Model_Inductives_GenClsFrame_2 CL3_Model_Inductives_GenClsFrame_3
  CL3_Model_Inductives_GenClsFrame_4 CL3_Model_Inductives_GenClsFrame_5 CL3_Model_Inductives_GenClsFrame_6
  CL3_Model_Inductives_GenClsFrame_7 CL3_Model_Inductives_GenClsFrame_8 CL3_Model_Inductives_GenClsFrame_9
  CL3_Model_Inductives_GenClsFrame_10 CL3_Model_Inductives_GenClsFrame_11 CL3_Model_Inductives_GenClsFrame_12
  CL3_Model_Inductives_GenClsFrame_13 CL3_Model_Inductives_GenClsFrame_14 CL3_Verify_Inductives_GenDepth_1
  CL3_Verify_Inductives_GenDepth_2 CL3_Verify_Inductives_GenDepth_3 CL3_Model_Inductives_ClassRecKit_1
  CL3_Model_Inductives_ClassRecKit_2 CL3_Model_Inductives_ClassRecKit_3 CL3_Model_Inductives_ClassRecKit_4
  CL3_Model_Inductives_ClassRecKit_5 CL3_Kernel_TypeChecker_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Kernel_Inductives_GenRec_1 CL3_Model_Inductives_ClassGenStep_1
  CL3_Model_Inductives_TargetIhData_1 CL3_Model_Inductives_TargetIhData_2
  CL3_Verify_Inductives_ClassGenMinorSyn_1 CL3_Model_Inductives_TargetCallKit_1
  CL3_Model_Inductives_TargetCallKit_2 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_4 CL3_Model_Inductives_BlockRecPreRun_5
  CL3_Model_Inductives_BlockRecPreRun_6 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_8 CL3_Model_Inductives_BlockRecPreRun_9
  CL3_Model_Inductives_BlockRecPreRun_10 CL3_Model_Inductives_BlockRecPreRun_11
  CL3_Model_Inductives_BlockRecPreRun_12 CL3_Model_Inductives_BlockRecPreRun_13
  CL3_Model_Inductives_BlockRecPreRun_14 CL3_Model_Inductives_BlockRecPreRun_15
  CL3_Model_Inductives_BlockRecPreRun_16 CL3_Model_Inductives_BlockRecPreRun_17
  CL3_Model_Inductives_GenRecPreRun_1 CL3_Model_Inductives_GenRecPreRun_2 CL3_Model_Inductives_GenRecPreRun_3
  CL3_Model_Inductives_GenRecPreRun_4 CL3_Model_Inductives_GenRecPreRun_5 CL3_Model_Inductives_GenRecPreRun_6
  CL3_Model_Inductives_GenRecPreRun_7 CL3_Model_Inductives_GenRecPreRun_8 CL3_Model_Inductives_GenRecPreRun_9
  CL3_Model_Inductives_GenRecPreRun_10 CL3_Model_Inductives_ClassGenMinor_1 CL3_Model_Inductives_DeclNative_1
  CL3_Model_Inductives_GenClsCall_1 CL3_Model_Inductives_GenClsCall_2 CL3_Model_Inductives_GenClsCall_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genPdoms_read  Model_Inductives_GenClsCall.lean:300 *)
Theorem CL_Model_genPdoms_read:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
       CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out (FST (R)) (FST (SND (R))) (FST (SND (SND (R)))) (FST (SND (SND (SND (R))))) (FST (SND (SND (SND (SND (R)))))) (FST (SND (SND (SND (SND (SND (R))))))) (FST (SND (SND (SND (SND (SND (SND (R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (R))))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) ==>
       CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) ==>
       CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
       (!(mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
          (!(psi:CL_Name -> num) (c:num).
             c < LENGTH (CL_tgtRs out) ==>
             LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) = LENGTH (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).pre /\
             (!(i:num) (b:CL_Expr).
                oEL i (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).pre = SOME b ==>
                CL_Verify_denote (FST mpC) envC psi i b = SOME (CL_List_getD (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) i CL_Term_instInhabitedTerm))))
)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  ‘oEL c (CL_tgtRs out) = SOME (EL c (CL_tgtRs out))’ by simp[oEL_THM] >>
  mp_tac (Q.SPECL [‘envC’,‘mpC’] (UNDISCH (Q.SPEC ‘L’ CL_Model_recStage_tyPis))) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [‘pp’,‘CL_tgtRs out’,‘FF’] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [‘c’,‘EL c (CL_tgtRs out)’] mp_tac) >>
  impl_tac >- simp[] >> disch_then (qspec_then ‘psi’ strip_assume_tac) >>
  mp_tac (Q.SPECL [‘FF’,‘env1’,‘envC’,‘pp’,‘nb’,‘pos’,‘block’,‘out’,‘R’]
    (UNDISCH (Q.SPEC ‘L’ CL_Model_genRun_binders))) >>
  rpt (impl_tac >- simp[]) >>
  disch_then (qspec_then ‘mpC’ mp_tac) >> impl_tac >- simp[] >>
  disch_then (qspecl_then [‘psi’,‘c’] mp_tac) >> impl_tac >- simp[] >>
  strip_tac >> gvs[] >>
  qpat_assum ‘CL_openPisAtFvars _ _ 0 = SOME (fvs,_)’
    (assume_tac o MATCH_MP CL_Verify_openPisAtFvars_length) >>
  ‘CL_BlockShape_rulePrefixAt pp c <= CL_BlockShape_majorIdxAt pp c’ by
    (mp_tac (Q.SPECL [‘envC’,‘pp’,‘CL_tgtRs out’,‘FF’] CL_Model_blockRecHrPle) >> simp[]) >>
  conj_tac >- (fs[CL_Model_blockRulePdomsAV_def,LENGTH_TAKE_EQ] >> numLib.DECIDE_TAC) >>
  rpt strip_tac >>
  ‘i < LENGTH (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).pre’ by
    metis_tac[oEL_EQ_EL] >>
  ‘i < LENGTH fvs’ by (fs[] >> numLib.DECIDE_TAC) >>
  ‘oEL i fvs = SOME (EL i fvs)’ by simp[oEL_THM] >>
  qpat_x_assum ‘!j x. oEL j fvs = SOME x ==> ?pd. _’
    (qspecl_then [‘i’,‘EL i fvs’] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum ‘!i x nd. _’ (qspecl_then [‘i’,‘EL i fvs’,‘b’] mp_tac) >>
  impl_tac >- simp[] >>
  impl_tac >- fs[oEL_EQ_EL,EL_APPEND_EQN] >> strip_tac >>
  ‘CL_Verify_denote (FST mpC) envC psi i b = SOME pd’ by
    metis_tac[CL_Verify_denote_erasedEq] >>
  fs[CL_Model_blockRulePdomsAV_def,CL_List_getD_def,oEL_EQ_EL,LENGTH_TAKE_EQ,EL_TAKE,CL_Option_getD_def] >>
  simp[oEL_THM,LENGTH_TAKE_EQ,EL_TAKE] >> IF_CASES_TAC >> fs[EL_TAKE] >> numLib.DECIDE_TAC
QED

(* Lean: ConLeche.Model.genPdoms_eq  Model_Inductives_GenClsCall.lean:331 *)
Theorem CL_Model_genPdoms_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
       CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out (FST (R)) (FST (SND (R))) (FST (SND (SND (R)))) (FST (SND (SND (SND (R))))) (FST (SND (SND (SND (SND (R)))))) (FST (SND (SND (SND (SND (SND (R))))))) (FST (SND (SND (SND (SND (SND (SND (R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (R))))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) ==>
       CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) ==>
       CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
       (!(mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
          (!(psi:CL_Name -> num) (c:num) (T:num).
             c < LENGTH (CL_tgtRs out) ==>
             T < LENGTH (CL_tgtRs out) ==>
             CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi T = CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c))
)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  rename1 ‘_ = CL_Model_blockRulePdomsAV _ _ _ _ _ c’ >>
  rename1 ‘CL_Model_blockRulePdomsAV _ _ _ _ _ k = _’ >>
  let
    fun read k =
      mp_tac (Q.SPECL [‘FF’,‘env1’,‘envC’,‘pp’,‘nb’,‘pos’,‘block’,‘out’,‘R’]
        (UNDISCH (Q.SPEC ‘L’ CL_Model_genPdoms_read))) >>
      rpt (impl_tac >- simp[]) >>
      disch_then (qspec_then ‘mpC’ mp_tac) >> impl_tac >- simp[] >>
      disch_then (qspecl_then [‘psi’,k] mp_tac) >> simp[] >> strip_tac
  in
    read ‘c’ >> read ‘k’
  end >>
  simp[LIST_EQ_REWRITE] >> rpt strip_tac >>
  qabbrev_tac ‘pre = (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).pre’ >>
  ‘x < LENGTH pre’ by fs[] >>
  ‘oEL x pre = SOME (EL x pre)’ by simp[oEL_THM] >>
  ntac 2 (qpat_x_assum ‘!i b. oEL i pre = SOME b ==> _’
    (qspecl_then [‘x’,‘EL x pre’] mp_tac) >> simp[] >> strip_tac) >>
  fs[CL_List_getD_def,oEL_THM,CL_Option_getD_def] >> gvs[]
QED

local
  fun enter_model th =
    mp_tac (Q.SPECL [‘FF’,‘env1’,‘envC’,‘pp’,‘nb’,‘pos’,‘block’,‘out’,‘R’]
      (UNDISCH (Q.SPEC ‘L’ th))) >>
    ntac 3 (impl_tac >- first_assum ACCEPT_TAC) >>
    disch_then (qspec_then ‘mpC’ mp_tac) >> impl_tac >- simp[]
in
  fun use_model th args = enter_model th >>
    disch_then (qspecl_then args mp_tac) >> rpt (impl_tac >- simp[])
  fun use_model_find th args = enter_model th >>
    impl_tac >- first_assum ACCEPT_TAC >>
    disch_then (qspecl_then args mp_tac) >> rpt (impl_tac >- simp[])
end

Theorem gen_spine_lift_suffix:
  !(L:'V CL_SetTheory_ops) xs rho k pds ys.
    CL_SetTheory L ==>
    CL_Semantics_SpineFit L (CL_Semantics_consList (TAKE k xs) rho) pds ys ==>
    CL_Semantics_SpineFit L (CL_Semantics_consList xs rho)
      (CL_Model_liftDomsK (LENGTH xs - k) 0 pds) ys
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [‘DROP k xs’,‘CL_Semantics_consList (TAKE k xs) rho’,‘pds’,‘[]’,‘ys’]
    (UNDISCH (Q.SPEC ‘L’ CL_Model_spineFit_liftDomsK_insert))) >>
  simp[CL_Semantics_consList_nil,LENGTH_DROP,GSYM CL_Semantics_consList_append]
QED

(* Lean: ConLeche.Model.genIhMot  Model_Inductives_GenClsCall.lean:347 *)
Theorem CL_Model_genIhMot:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
       CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out (FST (R)) (FST (SND (R))) (FST (SND (SND (R)))) (FST (SND (SND (SND (R))))) (FST (SND (SND (SND (SND (R)))))) (FST (SND (SND (SND (SND (SND (R))))))) (FST (SND (SND (SND (SND (SND (SND (R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (R))))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) ==>
       CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) ==>
       CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
       (!(mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
          (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL j (CL_tgtRs out) = SOME r ==>
             (!(i:num) (ctor:CL_ConstantVal # num).
                oEL i (SND (SND (SND r))) = SOME ctor ==>
                (?(iT:CL_Name). CL_Env_findQ envC (FST ctor).name = SOME (CL_ConstantInfo_ctorInfo (FST ctor) (CL_tgtMajorsOf out j).nPc (SND ctor) iT)))) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V) (c:num).
             c < LENGTH (CL_tgtRs out) ==>
             (!(j:num).
                j < CL_Model_blockRecNCt (CL_tgtRs out) c ==>
                (!(xs:'V list) (fs:'V list).
                   LENGTH xs = LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) ==>
                   CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c ++ CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j) (xs ++ fs) ==>
                   (!(q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))).
                      MEM q (CL_Model_genIhdAV (FST mpC) envC (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) (FST (SND R)) psi c j) ==>
                      (!(bs:'V list).
                         CL_Semantics_SpineFit L (CL_Semantics_consList (xs ++ fs) rho) (FST (SND q)) bs ==>
                         (?(t:num) (st:num) (pds:CL_Term_Term list).
                            FST q < LENGTH (CL_tgtRs out) /\
                            CL_Model_genClsOf (FST (SND R)) (FST q) = t /\
                            CL_ClassRead_motiveSlot (<| slots := (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).slots ; recCls := [] |> : CL_ClassRead) t = SOME st /\
                            (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).nP + st < LENGTH (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).pre /\
                            LENGTH xs = LENGTH (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).pre /\
                            CL_BlockShape_rulePrefixAt pp (FST q) = LENGTH (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).pre /\
                            CL_List_getD (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) ((CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).nP + st) CL_Term_instInhabitedTerm =
                              CL_Semantics_mkPisAV pds (CL_Term_Term_sort (CL_Level_eval psi (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).elim)) /\
                            DROP (LENGTH (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).pre) (CL_Model_blockRecRdsAV (FST mpC) envC pp (CL_tgtRs out) psi (FST q)) =
                              CL_Model_liftDomsK (LENGTH (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).pre - ((CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).nP + st)) 0 pds /\
                            CL_Semantics_SpineFit L (CL_Semantics_consList (TAKE ((CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).nP + st) xs) rho) pds
                              (MAP (CL_Semantics_interp L (CL_Semantics_consList bs (CL_Semantics_consList (xs ++ fs) rho))) (FST (SND (SND q)) ++ [SND (SND (SND q))])))))))))
)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  ‘FST q < LENGTH (CL_tgtRs out)’ by
    (mp_tac (Q.SPECL [‘FF’,‘env1’,‘envC’,‘pp’,‘nb’,‘pos’,‘block’,‘out’,‘R’]
      CL_Model_genRun_cal) >> ntac 2 (impl_tac >- first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [‘FST mpC’,‘envC’,‘psi’,‘c’] mp_tac) >>
     impl_tac >- simp[] >> disch_then (qspec_then ‘j’ mp_tac) >>
     impl_tac >- simp[] >> disch_then (qspec_then ‘q’ mp_tac) >> simp[]) >>
  qpat_assum ‘MEM q _’ (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  use_model_find CL_Model_genIhFrame [‘psi’,‘c’,‘j’] >>
  disch_then (qspecl_then [‘n’,‘q’] mp_tac) >>
  impl_tac >- simp[oEL_THM] >> strip_tac >>
  qpat_x_assum ‘q = EL _ _’ (K ALL_TAC) >>
  use_model CL_Model_genPdoms_read [‘psi’,‘c’] >> strip_tac >>
  use_model CL_Model_genRun_binders [‘psi’,‘FST q’] >> strip_tac >>
  use_model CL_Model_genMotRds [‘psi’,‘c’,‘FST q’,‘t’,‘st’] >> strip_tac >>
  qabbrev_tac ‘g = CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R’ >>
  qabbrev_tac ‘Ds = CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c’ >>
  qabbrev_tac ‘Fs = CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j’ >>
  qabbrev_tac ‘k = g.nP + st’ >>
  qabbrev_tac ‘nF = (CL_Model_genCtorAt g (FST (SND R)) c j).nF’ >>
  ‘LENGTH Fs = nF’ by
    (unabbrev_all_tac >> use_model_find CL_Model_genMinorOpen [‘psi’,‘c’,‘j’] >>
     strip_tac >>
     simp[CL_Model_tgtFdomsAV_def,CL_Model_readOpenedDoms_length_eq] >>
     irule CL_Verify_openPisAtFvars_length >> metis_tac[]) >>
  mp_tac (Q.SPECL [‘Ds’,‘Fs’,‘rho’,‘xs’,‘fs’]
    (UNDISCH (Q.SPEC ‘L’ CL_Model_spineFit_append_at))) >>
  ntac 2 (impl_tac >- simp[]) >> strip_tac >>
  ‘LENGTH fs = nF’ by
    (drule_then (drule_then mp_tac) CL_Semantics_SpineFit_length_eq >> simp[]) >>
  ‘LENGTH xs = LENGTH g.pre’ by fs[] >>
  ‘LENGTH bs = LENGTH (FST (SND q))’ by
    (irule CL_Semantics_SpineFit_length_eq >> metis_tac[]) >>
  mp_tac (Q.SPECL [‘Ds’,‘rho’,‘xs’] (UNDISCH (Q.SPEC ‘L’ CL_Model_spineFit_mem_getD))) >>
  impl_tac >- simp[] >> disch_then (qspec_then ‘k’ mp_tac) >>
  impl_tac >- fs[Abbr‘k’] >> strip_tac >>
  ‘CL_Semantics_SpineFit L rho (Ds ++ Fs ++ FST (SND q)) ((xs ++ fs) ++ bs)’ by
    (mp_tac (Q.SPECL [‘Ds ++ Fs’,‘xs ++ fs’,‘FST (SND (q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))))’,‘bs’,‘rho’]
        (UNDISCH (Q.SPEC ‘L’ CL_Semantics_SpineFit_append))) >>
     ntac 2 (impl_tac >- first_assum ACCEPT_TAC) >> simp[APPEND_ASSOC]) >>
  qpat_assum ‘!sigma ys. _ ==> CL_Model_WellDenotedTy _ _ _’
    (qspecl_then [‘rho’,‘(xs ++ fs) ++ bs’] mp_tac) >>
  impl_tac >- simp[APPEND_ASSOC] >>
  disch_then (strip_assume_tac o REWRITE_RULE [CL_Model_WellDenotedTy_def]) >>
  ‘CL_Semantics_interp L (CL_Semantics_consList ((xs ++ fs) ++ bs) rho)
       (CL_Term_Term_bvar (LENGTH g.pre + nF + LENGTH (FST (SND q)) - 1 - k)) =
     CL_List_getD xs k (CL_SetTheory_pt L)’ by
    (PURE_REWRITE_TAC [CONJUNCT1 CL_Semantics_interp_def,GSYM APPEND_ASSOC] >>
     mp_tac (Q.SPECL [‘xs’,‘fs ++ bs’,‘rho’,‘k’]
       (UNDISCH (Q.SPEC ‘L’ CL_Model_consList_prefix_getD))) >>
     impl_tac >- fs[] >>
     simp[LENGTH_APPEND,AC arithmeticTheory.ADD_ASSOC arithmeticTheory.ADD_COMM]) >>
  ‘LENGTH pds = LENGTH (FST (SND (SND q)) ++ [SND (SND (SND q))])’ by
    (qpat_assum ‘DROP _ _ = CL_Model_liftDomsK _ _ _’ (mp_tac o AP_TERM “LENGTH:CL_Term_Term list -> num”) >>
     simp[LENGTH_DROP,CL_Model_liftDomsK_length] >> rw[] >> numLib.DECIDE_TAC) >>
  qexistsl_tac [‘t’,‘st’,‘pds’] >> simp[] >>
  mp_tac (Q.SPECL [‘R0’,‘pds’,
    ‘CL_Term_Term_bvar (LENGTH g.pre + nF + LENGTH (FST (SND (q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))))) - 1 - k)’,
    ‘FST (SND (SND (q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))))) ++ [SND (SND (SND q))]’,
    ‘CL_Semantics_consList ((xs ++ fs) ++ bs) rho’,
    ‘CL_Semantics_consList (TAKE k xs) rho’]
    (UNDISCH (Q.SPEC ‘L’ CL_Model_spineFit_of_wellDenoted_mkAppN_pi))) >>
  gvs[CL_Semantics_consList_append] >> metis_tac[CL_SetTheory_IsTy_ne_pt]
QED

(* Lean: ConLeche.Model.genCallTy  Model_Inductives_GenClsCall.lean:423 *)
Theorem CL_Model_genCallTy:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
       CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out (FST (R)) (FST (SND (R))) (FST (SND (SND (R)))) (FST (SND (SND (SND (R))))) (FST (SND (SND (SND (SND (R)))))) (FST (SND (SND (SND (SND (SND (R))))))) (FST (SND (SND (SND (SND (SND (SND (R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (R))))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) ==>
       CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) ==>
       CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
       (!(mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
          (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL j (CL_tgtRs out) = SOME r ==>
             (!(i:num) (ctor:CL_ConstantVal # num).
                oEL i (SND (SND (SND r))) = SOME ctor ==>
                (?(iT:CL_Name). CL_Env_findQ envC (FST ctor).name = SOME (CL_ConstantInfo_ctorInfo (FST ctor) (CL_tgtMajorsOf out j).nPc (SND ctor) iT)))) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V) (c:num).
             c < LENGTH (CL_tgtRs out) ==>
             (!(j:num).
                j < CL_Model_blockRecNCt (CL_tgtRs out) c ==>
                (!(xs:'V list) (fs:'V list).
                   LENGTH xs = LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) ==>
                   CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c ++ CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j) (xs ++ fs) ==>
                   (!(q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))).
                      MEM q (CL_Model_genIhdAV (FST mpC) envC (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) (FST (SND R)) psi c j) ==>
                      (!(bs:'V list).
                         CL_Semantics_SpineFit L (CL_Semantics_consList (xs ++ fs) rho) (FST (SND q)) bs ==>
                         FST q < LENGTH (CL_tgtRs out) /\
                         LENGTH xs = CL_BlockShape_rulePrefixAt pp (FST q) /\
                         CL_Semantics_SpineFit L rho (CL_Model_blockRecRdsAV (FST mpC) envC pp (CL_tgtRs out) psi (FST q)) (xs ++ (MAP (CL_Semantics_interp L (CL_Semantics_consList bs (CL_Semantics_consList (xs ++ fs) rho))) (FST (SND (SND q))) ++ [CL_Semantics_interp L (CL_Semantics_consList bs (CL_Semantics_consList (xs ++ fs) rho)) (SND (SND (SND q)))]))))))))
)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  use_model_find CL_Model_genIhMot [‘psi’,‘rho’,‘c’] >>
  disch_then (qspec_then ‘j’ mp_tac) >> impl_tac >- simp[] >>
  disch_then (qspecl_then [‘xs’,‘fs’] mp_tac) >> ntac 2 (impl_tac >- simp[]) >>
  disch_then (qspec_then ‘q’ mp_tac) >> impl_tac >- simp[] >>
  disch_then (qspec_then ‘bs’ mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  use_model CL_Model_genPdoms_eq [‘psi’,‘c’,‘FST q’] >> strip_tac >>
  qabbrev_tac ‘g = CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R’ >>
  qabbrev_tac ‘rds = CL_Model_blockRecRdsAV (FST mpC) envC pp (CL_tgtRs out) psi (FST q)’ >>
  qabbrev_tac ‘Ds = CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c’ >>
  qabbrev_tac ‘Fs = CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j’ >>
  qabbrev_tac ‘ys = MAP (CL_Semantics_interp L (CL_Semantics_consList bs (CL_Semantics_consList (xs ++ fs) rho)))
    (FST (SND (SND q)) ++ [SND (SND (SND q))])’ >>
  ‘CL_Semantics_SpineFit L rho Ds xs’ by
    (mp_tac (Q.SPECL [‘Ds’,‘Fs’,‘rho’,‘xs’,‘fs’]
      (UNDISCH (Q.SPEC ‘L’ CL_Model_spineFit_append_at))) >> simp[]) >>
  ‘Ds = TAKE (LENGTH g.pre) rds’ by
    gvs[Abbr‘rds’,Abbr‘Ds’,CL_Model_blockRulePdomsAV_def] >>
  qabbrev_tac ‘k = g.nP + st’ >>
  ‘CL_Semantics_SpineFit L (CL_Semantics_consList xs rho) (DROP (LENGTH g.pre) rds) ys’ by
    (mp_tac (UNDISCH (Q.SPECL [‘L’,‘xs’,‘rho’,‘k’,‘pds’,‘ys’]
        gen_spine_lift_suffix)) >>
     impl_tac >- first_assum ACCEPT_TAC >> gvs[]) >>
  ‘CL_Semantics_SpineFit L rho (TAKE (LENGTH g.pre) rds ++ DROP (LENGTH g.pre) rds) (xs ++ ys)’ by
    (irule CL_Semantics_SpineFit_append >> metis_tac[]) >>
  gvs[Abbr‘ys’,MAP_APPEND]
QED

(* Lean: ConLeche.Model.genMot_idxFit  Model_Inductives_GenClsCall.lean:469 *)
Theorem CL_Model_genMot_idxFit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
       CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out (FST (R)) (FST (SND (R))) (FST (SND (SND (R)))) (FST (SND (SND (SND (R))))) (FST (SND (SND (SND (SND (R)))))) (FST (SND (SND (SND (SND (SND (R))))))) (FST (SND (SND (SND (SND (SND (SND (R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (R))))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) ==>
       CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) ==>
       CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
       (!(mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V) (c:num).
             c < LENGTH (CL_tgtRs out) ==>
             (!(xs:'V list).
                CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) xs ==>
                CL_List_getD xs (CL_Model_classMotPos (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) (CL_Model_genClsOf (FST (SND R)) c)) (CL_SetTheory_pt L) <> CL_SetTheory_pt L ==>
                (?(is:'V list).
                   CL_Semantics_SpineFit L (CL_Semantics_consList xs rho)
                     (TAKE (CL_Model_tgtMajor out c).nIdx (DROP (CL_BlockShape_rulePrefixAt pp c) (CL_Model_blockRecRdsAV (FST mpC) envC pp (CL_tgtRs out) psi c))) is))))
)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  mp_tac (Q.SPECL [‘FF’,‘env1’,‘envC’,‘pp’,‘nb’,‘pos’,‘block’,‘out’,‘R’] CL_Model_genRun_motive) >>
  ntac 2 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then ‘c’ mp_tac) >> simp[] >> strip_tac >>
  ‘CL_ClassRead_motiveSlot
     (<|slots := (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).slots; recCls := []|> : CL_ClassRead)
     (CL_Model_genClsOf (FST (SND R)) c) = SOME s’ by
    fs[CL_GenRecRun_g_def,CL_genRecGen_def] >>
  use_model CL_Model_genMotRds [‘psi’,‘c’,‘c’,‘CL_Model_genClsOf (FST (SND R)) c’,‘s’] >> strip_tac >>
  use_model CL_Model_genRun_binders [‘psi’,‘c’] >> strip_tac >>
  use_model CL_Model_genPdoms_read [‘psi’,‘c’] >> strip_tac >>
  qabbrev_tac ‘g = CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R’ >>
  qabbrev_tac ‘Ds = CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c’ >>
  qabbrev_tac ‘rds = CL_Model_blockRecRdsAV (FST mpC) envC pp (CL_tgtRs out) psi c’ >>
  qabbrev_tac ‘nIdx = (CL_Model_tgtMajor out c).nIdx’ >>
  ‘s < LENGTH g.slots’ by
    (drule CL_ClassRead_motiveSlot_lt >> simp[]) >>
  ‘LENGTH g.pre = g.nP + LENGTH g.slots’ by
    (mp_tac (Q.SPEC ‘g’ CL_ClassGen_prefixBinders_scoped) >>
     impl_tac >- simp[] >> disch_then (qspec_then ‘g.pre’ mp_tac) >>
     fs[CL_ClassGenScoped_def]) >>
  qabbrev_tac ‘k = g.nP + s’ >>
  ‘k < LENGTH Ds’ by (fs[Abbr‘k’] >> numLib.DECIDE_TAC) >>
  ‘LENGTH xs = LENGTH g.pre’ by
    (drule_then (drule_then mp_tac) CL_Semantics_SpineFit_length_eq >> simp[]) >>
  ‘CL_List_getD xs k (CL_SetTheory_pt L) <> CL_SetTheory_pt L’ by
    fs[CL_Model_classMotPos_def,CL_Option_getD_def,Abbr‘k’] >>
  mp_tac (Q.SPECL [‘Ds’,‘rho’,‘xs’] (UNDISCH (Q.SPEC ‘L’ CL_Model_spineFit_mem_getD))) >>
  impl_tac >- simp[] >> disch_then (qspec_then ‘k’ mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  ‘?vs. CL_Semantics_SpineFit L (CL_Semantics_consList (TAKE k xs) rho) pds vs’ by
    (CCONTR_TAC >>
     ‘CL_Semantics_interp L (CL_Semantics_consList (TAKE k xs) rho) (CL_Semantics_mkPisAV pds R0)
         = CL_SetTheory_unitSet L’ by
       (qpat_assum ‘R0 = CL_Term_Term_sort _’ SUBST1_TAC >>
        irule CL_Semantics_mkPisAV_sort_eq_unitSet >> fs[]) >>
     gvs[CL_SetTheory_mem_unitSet_iff]) >>
  ‘CL_Semantics_SpineFit L (CL_Semantics_consList xs rho) (DROP (LENGTH g.pre) rds) vs’ by
    (mp_tac (UNDISCH (Q.SPECL [‘L’,‘xs’,‘rho’,‘k’,‘pds’,‘vs’]
        gen_spine_lift_suffix)) >>
     impl_tac >- first_assum ACCEPT_TAC >> gvs[]) >>
  ‘nIdx <= LENGTH (DROP (LENGTH g.pre) rds)’ by
    (PURE_REWRITE_TAC [LENGTH_DROP] >> numLib.DECIDE_TAC) >>
  qexists_tac ‘TAKE nIdx vs’ >>
  mp_tac (Q.SPECL [‘DROP (LENGTH g.pre) rds’,‘CL_Semantics_consList xs rho’,‘vs’]
      (UNDISCH (Q.SPEC ‘L’ CL_Model_spineFit_take))) >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_then (qspec_then ‘nIdx’ mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> gvs[]
QED
