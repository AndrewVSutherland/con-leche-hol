Theory CL3_Model_Inductives_GenClsMinor_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL3_Semantics_Interp_1 CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_Positivity CL_Semantics_Interp_1 CLT_Kernel_Env
  CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT_SetTheory_Derive_Pt CL_Semantics_Kit_1
  CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck
  CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs CL_Verify_Denote_1 CL_Verify_Denote_IndFrame_1
  CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CL_Verify_Denote_Inst_1
  CL_Verify_Denote_ErasedEq_1 CL_Model_WellDenotedTransport_1 CLT_Semantics_Tower_TowerKit CLT_Term_Subst
  CLT_SetTheory_Core CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CL_Model_Env_EnvModel_1
  CL_Verify_Denote_Lemmas_1 CL_Verify_Subst_1 CLT_Verify_Shift CLT_Model_Currency CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Inductives_ClassGenMinor_1 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_GenRecPreRun_1
  CL3_Model_Inductives_GenRecPreRun_2 CL3_Model_Inductives_GenRecPreRun_3 CL3_Model_Inductives_GenRecPreRun_4
  CL3_Model_Inductives_GenRecPreRun_5 CL3_Model_Inductives_GenRecPreRun_6 CL3_Model_Inductives_GenRecPreRun_7
  CL3_Model_Inductives_GenRecPreRun_8 CL3_Model_Inductives_GenRecPreRun_9 CL3_Model_Inductives_GenRecPreRun_10
  CL3_Model_Inductives_DeclNative_1 CL3_Verify_Inductives_GenDepth_1 CL3_Verify_Inductives_GenDepth_2
  CL3_Verify_Inductives_GenDepth_3 CL3_Model_Inductives_ClassRecKit_1 CL3_Model_Inductives_ClassRecKit_2
  CL3_Model_Inductives_ClassRecKit_3 CL3_Model_Inductives_ClassRecKit_4 CL3_Model_Inductives_ClassRecKit_5
  CL3_Kernel_Inductives_GenRec_1 CL3_Model_Inductives_GenRecAssembly_1 CL3_Model_Inductives_GenRecAssembly_2
  CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Inductives_TargetIhData_1 CL3_Model_Inductives_TargetIhData_2
  CL3_Model_Inductives_GenClsSem_1 CL3_Model_Inductives_GenClsSem_2 CL3_Model_Inductives_GenClsSem_3
  CL3_Model_Inductives_GenClsSem_4 CL3_Model_Inductives_GenClsSem_5 CL3_Model_Inductives_GenClsSem_6
  CL3_Model_Inductives_GenClsSem_7 CL3_Model_Inductives_GenClsSem_8 CL3_Model_Inductives_GenClsSem_9
  CL3_Model_Inductives_GenClsSem_10 CL3_Model_Inductives_GenClsSem_11 CL3_Model_Inductives_GenClsSem_12
  CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3
  CL3_Model_Inductives_BlockRecMem_4 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_ClassGenStep_1 CL3_Model_Inductives_GenRecRules_1 CL3_Model_Inductives_GenRecRules_2
  CL3_Model_Inductives_GenRecRules_3 CL3_Model_Inductives_GenRecRules_4 CL3_Model_Inductives_GenRecRules_5
  CL3_Model_Inductives_GenRecRules_6 CL3_Model_Inductives_GenRecRules_7 CL3_Model_Inductives_GenRecRules_8
  CL3_Model_Inductives_GenRecRules_9 CL3_Model_Inductives_GenRecRules_10 CL3_Model_Inductives_GenRecRules_11
  CL3_Model_Inductives_GenRecRules_12 CL3_Model_Inductives_GenRecRules_13 CL3_Model_Inductives_GenRecRules_14
  CL3_Model_Inductives_GenRecRules_15 CL3_Model_Inductives_GenRecRules_16 CL3_Model_Inductives_GenRecRules_17
  CL3_Model_Inductives_GenRecRules_18 CL3_Model_Inductives_GenRecRules_19 CL3_Model_Inductives_GenRecRules_20
  CL3_Model_Inductives_GenRecRules_21 CL3_Model_Inductives_GenRecRules_22 CL3_Model_Inductives_GenRecRules_23
  CL3_Model_Inductives_GenRecRules_24 CL3_Model_Inductives_GenRecRules_25 CL3_Model_Inductives_GenRecRules_26
  CL3_Model_Inductives_GenRecRules_27 CL3_Model_Inductives_GenRecRules_28 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_4 CL3_Model_Inductives_BlockRecPreRun_5
  CL3_Model_Inductives_BlockRecPreRun_6 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_8 CL3_Model_Inductives_BlockRecPreRun_9
  CL3_Model_Inductives_BlockRecPreRun_10 CL3_Model_Inductives_BlockRecPreRun_11
  CL3_Model_Inductives_BlockRecPreRun_12 CL3_Model_Inductives_BlockRecPreRun_13
  CL3_Model_Inductives_BlockRecPreRun_14 CL3_Model_Inductives_BlockRecPreRun_15
  CL3_Model_Inductives_BlockRecPreRun_16 CL3_Model_Inductives_BlockRecPreRun_17
  CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_ClassGenMinorSyn_1 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_GenCallKit_1
  CL3_Model_Inductives_GenCallKit_2 CL3_Model_Inductives_GenCallKit_3 CL3_Model_Inductives_TargetOutRows_1
  CL3_Model_Inductives_TargetOutRows_2 CL3_Model_Inductives_GenClsMinor_1 CL3_Model_Inductives_GenClsMinor_2
  CL3_Model_Inductives_GenClsMinor_3 CL3_Model_Inductives_GenClsMinor_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* helper: T2 and T3 copies of fvarTypeD agree *)
Theorem fvarTypeD_bridge:
  !e. CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD e = CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD e
Proof
  Cases_on `e` >> simp [CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def, CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.Model.genCls_minor  Model_Inductives_GenClsMinor.lean:509 *)
Theorem CL_Model_genCls_minor:
    !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
       CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
       CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) ==>
       CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
       (!(mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
          (!(j:num) (r:CL_ConstantVal # CL_Expr list # num # (CL_ConstantVal # num) list).
       oEL j (CL_tgtRs out) = SOME r ==>
       !(i:num) (ctor:CL_ConstantVal # num).
         oEL i (SND (SND (SND r))) = SOME ctor ==>
         ?(iT:CL_Name).
           CL_Env_findQ envC (FST ctor).name =
             SOME (CL_ConstantInfo_ctorInfo (FST ctor) (CL_tgtMajorsOf out j).nPc (SND ctor) iT)) ==>
          !(psi:CL_Name -> num) (rho:num -> 'V) (c:num).
            c < LENGTH (CL_tgtRs out) ==>
            !(j:num).
              j < CL_Model_blockRecNCt (CL_tgtRs out) c ==>
              !(xs:'V list).
                CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) xs ==>
                !(fs:'V list).
                  CL_Semantics_SpineFit L (CL_Semantics_consList xs rho) (CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j) fs ==>
                  !(hs:'V list).
                    LENGTH hs = LENGTH (CL_Model_genIhdAV (FST mpC) envC (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) (FST (SND R)) psi c j) ==>
                    (!(l:num) (q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))) (hv:'V).
                       oEL l (CL_Model_genIhdAV (FST mpC) envC (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) (FST (SND R)) psi c j) = SOME q ==>
                       oEL l hs = SOME hv ==>
                       L.Mem hv
                         (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho)
                            (CL_Model_genIhDomAV (LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) + LENGTH (CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j))
                               (CL_Model_classMotPos (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) (CL_Model_genClsOf (FST (SND R)) (FST q))) q))) ==>
                    L.Mem
                      (FOLDL (CL_SetTheory_app L)
                         (CL_List_getD xs ((CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R).nP + CL_Model_genMinorSlot (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) (FST (SND R)) c j) (CL_SetTheory_pt L)) (fs ++ hs))
                      (FOLDL (CL_SetTheory_app L) (CL_List_getD xs (CL_Model_classMotPos (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) (CL_Model_genClsOf (FST (SND R)) c)) (CL_SetTheory_pt L)) (MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho)) (CL_Model_tgtEsAV pp out (FST mpC) envC psi c j) ++ [CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho) (CL_Model_tgtMkAV pp out (FST mpC) envC psi c j)])) /\
                    CL_SetTheory_IsTy L (FOLDL (CL_SetTheory_app L) (CL_List_getD xs (CL_Model_classMotPos (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) (CL_Model_genClsOf (FST (SND R)) c)) (CL_SetTheory_pt L)) (MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho)) (CL_Model_tgtEsAV pp out (FST mpC) envC psi c j) ++ [CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho) (CL_Model_tgtMkAV pp out (FST mpC) envC psi c j)]))))
Proof
  let
    fun qxchl qs f = List.foldr (fn (q,t) => Q.X_CHOOSE_THEN q t) f qs
  in
  rpt (GEN_TAC ORELSE DISCH_TAC) >>
  qspecl_then [`FF`,`env1`,`envC`,`pp`,`nb`,`pos`,`block`,`out`,`R`] mp_tac CL_Model_genMinorSetup >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`c`,`j`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qxchl [`cls`,`s`,`x`,`TT`,`res`,`ws`,`ihs`] strip_assume_tac)
  >> qspecl_then [`L`] mp_tac CL_Model_genRun_binders >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`FF`,`env1`,`envC`,`pp`,`nb`,`pos`,`block`,`out`,`R`] mp_tac) >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`mpC`] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`psi`,`c`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qxchl [`cc`,`ty`,`ifs`,`body`] strip_assume_tac) >>
  qmatch_asmsub_abbrev_tac `CL_ClassGenScoped gg` >>
  `oEL c (CL_tgtRs out) = SOME (EL c (CL_tgtRs out))` by simp [oEL_THM] >>
  qspec_then `L` mp_tac CL_Model_recStage_tyPis >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`envC`,`mpC`] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`pp`,`CL_tgtRs out`,`FF`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`c`,`EL c (CL_tgtRs out)`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `psi` mp_tac) >>
  disch_then (qxchl [`fvs1`,`concl1`] strip_assume_tac)
  >> `LENGTH gg.pre = gg.nP + LENGTH gg.slots` by
    (`CL_ClassGen_prefixBinders gg = SOME gg.pre` by fs [CL_ClassGenScoped_def] >>
     imp_res_tac CL_ClassGen_prefixBinders_scoped)
  >> `s < LENGTH gg.slots` by fs [oEL_EQ_EL]
  >> `gg.nP + s < LENGTH gg.pre` by intLib.ARITH_TAC
  >> `CL_BlockShape_rulePrefixAt pp c <= CL_BlockShape_majorIdxAt pp c` by
    (drule CL_Model_blockRecHrPle >> simp [])
  >> `LENGTH fvs1 = CL_BlockShape_majorIdxAt pp c + 1` by
    (irule CL_Verify_openPisAtFvars_length >> metis_tac [])
  >> `gg.nP + s < LENGTH fvs1` by intLib.ARITH_TAC
  >> `fvs = fvs1` by metis_tac [optionTheory.SOME_11, pairTheory.PAIR_EQ]
  >> `?y. oEL (gg.nP + s) fvs1 = SOME y` by simp [oEL_THM]
  >> `CL_Expr_ErasedEq (CL_Expr_fvarTypeD y) TT` by
    (qpat_x_assum `!i x nd. oEL i fvs = SOME x ==> _`
       (qspecl_then [`gg.nP + s`,`y`,`TT`] mp_tac) >>
     impl_tac >- fs [] >>
     impl_tac >- (fs [GSYM APPEND_ASSOC,oEL_EQ_EL,EL_APPEND1] >> intLib.ARITH_TAC) >>
     simp [])
  >> qpat_x_assum `!j x. oEL j fvs1 = SOME x ==> _`
       (qspecl_then [`gg.nP + s`,`y`] mp_tac)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> disch_then (qxchl [`pd`] strip_assume_tac)
  >> `CL_Verify_denote (FST mpC) envC psi (gg.nP + s) TT = SOME pd` by
    (qspecl_then [`FST mpC`,`envC`,`psi`,`CL_Expr_fvarTypeD y`,`TT`] mp_tac CL_Verify_denote_erasedEq >> simp [] >> disch_then (qspec_then `gg.nP + s` mp_tac) >> simp [])
  >> `LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) = LENGTH gg.pre` by
    (drule CL_Model_blockRulePdomsAV_length >>
     disch_then (qspecl_then [`envC`,`mpC`] mp_tac) >> simp [] >>
     disch_then (qspecl_then [`pp`,`CL_tgtRs out`,`FF`] mp_tac) >> simp [] >>
     disch_then (qspecl_then [`c`,`EL c (CL_tgtRs out)`] mp_tac) >> simp [])
  >> qabbrev_tac `pdms = CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c`
  >> `gg.nP + s < CL_BlockShape_rulePrefixAt pp c` by simp []
  >> `CL_List_getD pdms (gg.nP + s) CL_Term_instInhabitedTerm = pd` by
    (simp [Abbr`pdms`,CL_Model_blockRulePdomsAV_def,CL_List_getD_def,oEL_THM,EL_TAKE] >>
     fs [oEL_EQ_EL, CL_Option_getD_def])
  >> `L.Mem (CL_List_getD xs (gg.nP + s) (CL_SetTheory_pt L)) (CL_Semantics_interp L (CL_Semantics_consList (TAKE (gg.nP + s) xs) rho) pd)` by
    (drule CL_Semantics_FixKI_spineFit_getD_mem' >>
     disch_then (qspecl_then [`rho`,`pdms`,`xs`,`gg.nP + s`] mp_tac) >> simp [])
  >> `!n p k. CL_Term_Term_liftN 1 ((FST mpC) n p) k = (FST mpC) n p` by
    (rpt gen_tac >> qspecl_then [`L`,`envC`,`FST mpC`,`n`,`p`,`k`] mp_tac CL_Model_EnvModel_acval_closed >> simp [])
  >> `CL_Verify_denote (FST mpC) envC psi (LENGTH gg.pre) TT = SOME (CL_Term_Term_liftN (LENGTH gg.pre - (gg.nP + s)) pd 0)` by
    (qspecl_then [`envC`,`psi`,`FST mpC`] mp_tac CL_Verify_denote_lift >> simp [] >>
     disch_then (qspecl_then [`gg.nP + s`,`TT`] mp_tac) >>
     impl_tac >- fs [CL_ScB_def] >>
     disch_then (qspec_then `LENGTH gg.pre` mp_tac) >> simp [] >> intLib.ARITH_TAC)
  >> qabbrev_tac `fws = CL_Model_tgtFieldFvs pp out c j`
  >> qabbrev_tac `dd = LENGTH gg.pre`
  >> `CL_ScB dd x.tyD /\ CL_ScB dd x.tyN` by
    (`gg.nP <= dd` by (qpat_assum `dd = gg.nP + LENGTH gg.slots` (fn th => simp [th])) >>
     `CL_ScB gg.nP x.tyD /\ CL_ScB gg.nP x.tyN` by
       (qpat_assum `CL_ClassGenScoped gg` (fn th =>
          let val ts = CONJUNCTS (REWRITE_RULE [CL_ClassGenScoped_def] th) in
            qspecl_then [`cls`,`x`] mp_tac (List.nth(ts,4)) >>
            qspecl_then [`cls`,`x`] mp_tac (List.nth(ts,5)) >> simp []
          end)) >>
     conj_tac >> irule CL_ScB_mono >> qexists_tac `gg.nP` >> fs [])
  >> `LENGTH fws = x.nF /\
      (!k y. oEL k fws = SOME y ==> ?ty. y = CL_Expr_fvar (dd + k) ty /\ CL_ScB (dd + k) ty) /\
      CL_ScB (dd + x.nF) res` by metis_tac [CL_ScB_openPis]
  >> `!fk fy. oEL fk fws = SOME fy ==> CL_ScB (dd + x.nF) fy` by
    (rpt gen_tac >> disch_tac >>
     qpat_x_assum `!k y. oEL k fws = SOME y ==> ?ty. _`
       (qspecl_then [`fk`,`fy`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (Q.X_CHOOSE_THEN `fty` strip_assume_tac) >>
     `fk < x.nF` by fs [oEL_EQ_EL] >>
     qpat_x_assum `fy = CL_Expr_fvar _ _` SUBST_ALL_TAC >>
     qspecl_then [`dd + x.nF`,`dd + fk`,`fty`] mp_tac CL_ScB_fvar >>
     impl_tac >- simp [] >>
     impl_tac >- first_assum ACCEPT_TAC >> disch_then ACCEPT_TAC)
  >> `!y. MEM y fws ==> CL_ScB (dd + x.nF) y` by
    (simp [MEM_EL, GSYM oEL_EQ_EL] >> metis_tac [oEL_EQ_EL])
  >> `!i. i < x.nF ==> CL_ScB (dd + x.nF) (CL_List_getD ws i CL_instInhabitedExpr)` by
    (qspecl_then [`dd + x.nF`,`fws`,`x.tyN`,`ws`] mp_tac CL_ScB_targetPiDomsWith_getD >>
     `CL_ScB (dd + x.nF) x.tyN` by (irule CL_ScB_mono >> qexists_tac `dd` >> simp []) >>
     simp [])
  >> `!l i t tele. oEL l (CL_ClassCtor_recs x) = SOME (i,t,tele) ==> i < x.nF` by
    (rpt gen_tac >> disch_tac >>
     `MEM (i,t,tele) (CL_ClassCtor_recs x)` by (fs [oEL_EQ_EL] >> simp [EL_MEM]) >>
     qspecl_then [`x`,`i`,`t`,`tele`] mp_tac CL_ClassGen_recs_mem >>
     fs [CL_ClassCtor_recs_def])
  >> `!l tyh. oEL l ihs = SOME tyh ==> CL_ScB (dd + x.nF + l) tyh` by
    (rpt gen_tac >> disch_tac >>
     `l < LENGTH (CL_ClassCtor_recs x)` by fs [oEL_EQ_EL] >>
     `?q. oEL l (CL_ClassCtor_recs x) = SOME q` by simp [oEL_THM] >>
     PairCases_on `q` >>
     qpat_x_assum `!l i t tele. oEL l (CL_ClassCtor_recs x) = SOME (i,t,tele) ==> (?ty. _) /\ _`
       (qspecl_then [`l`,`q0`,`q1`,`q2`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     strip_tac >>
     `q0 < x.nF` by metis_tac [] >>
     `gg.nP + st < dd + x.nF + l` by
       (qspecl_then [`gg.nP`,`s`,`st`,`dd`,`x.nF`,`l`] mp_tac
          (numLib.DECIDE ``!p s t d f l:num. p+s<d /\ t<s ==> p+t<d+f+l``) >>
        impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
     `CL_ScB (dd + x.nF + l) (CL_List_getD ws q0 CL_instInhabitedExpr)` by
       (irule CL_ScB_mono >> qexists_tac `dd + x.nF` >> simp []) >>
     `CL_ScB (dd + x.nF + l) (CL_List_getD fws q0 CL_instInhabitedExpr)` by
       (irule CL_ScB_mono >> qexists_tac `dd + x.nF` >> simp [] >>
        qpat_x_assum `!k y. oEL k fws = SOME y ==> CL_ScB _ y`
          (qspecl_then [`q0`,`EL q0 fws`] mp_tac) >>
        simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM]) >>
     `tyh = ty'` by fs [] >>
     qspecl_then [`gg`,`q1`,`q2`,`st`,`CL_List_getD ws q0 CL_instInhabitedExpr`,
       `CL_List_getD fws q0 CL_instInhabitedExpr`,`dd + x.nF + l`,`ty'`] mp_tac CL_Model_genIhTy_scb >>
     rpt (impl_tac >- first_assum ACCEPT_TAC) >> simp [])
  >> qabbrev_tac `nds = MAP (CL_ClassGen_binder gg) fws ++ ihs`
  >> `!p. MEM p nds ==> CL_Expr_looseBVarsBounded 0 p` by
    (gen_tac >> simp [Abbr`nds`,MEM_APPEND,MEM_MAP] >>
     disch_then (DISJ_CASES_THEN2 (qxchl [`fld`] strip_assume_tac) assume_tac) >-
       (qpat_x_assum `MEM fld fws` mp_tac >> simp [MEM_EL] >>
        disch_then (qxchl [`fk`] strip_assume_tac) >>
        qpat_x_assum `!k y. oEL k fws = SOME y ==> ?ty. _`
          (qspecl_then [`fk`,`fld`] mp_tac) >>
        impl_tac >- fs [oEL_EQ_EL] >> strip_tac >>
        qpat_x_assum `fld = CL_Expr_fvar _ _` SUBST_ALL_TAC >>
        fs [CL_ClassGen_binder_def, CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def, CL_ScB_def]) >>
     qpat_x_assum `MEM p ihs` mp_tac >> simp [MEM_EL] >>
     disch_then (qxchl [`fk`] strip_assume_tac) >>
     qpat_x_assum `!l tyh. oEL l ihs = SOME tyh ==> _`
       (qspecl_then [`fk`,`p`] mp_tac) >>
     impl_tac >- fs [oEL_EQ_EL] >> simp [CL_ScB_def])
  >> qabbrev_tac `M = CL_List_getD gg.cls cls CL_instInhabitedTargetMajor`
  >> qabbrev_tac `ibs = DROP M.nPc (CL_Expr_getAppArgs res)`
  >> qabbrev_tac `ctorE = CL_Expr_mkAppN (CL_Expr_const (CL_ClassCtor_cv x).name M.lvls) (M.ds ++ fws)`
  >> `CL_ClassGen_motVar gg cls = CL_Expr_fvar (gg.nP + sc) (CL_Expr_sort CL_Level_zero)` by
    metis_tac [CL_ClassGen_motVar_eq]
  >> `CL_ScB (dd + x.nF) (CL_ClassGen_motVar gg cls)` by
    (ASM_REWRITE_TAC [] >> irule CL_ScB_fvar >> simp [CL_ScB_sort] >> intLib.ARITH_TAC)
  >> `!majarg. MEM majarg M.ds ==> CL_ScB (dd + x.nF) majarg` by
    (gen_tac >> disch_tac >>
     `CL_ScB gg.nP majarg` by
       (qpat_assum `CL_ClassGenScoped gg` (fn th =>
          qspecl_then [`cls`,`majarg`] mp_tac (List.nth(CONJUNCTS (REWRITE_RULE [CL_ClassGenScoped_def] th),2))) >>
        simp [Abbr`M`] >> fs [Abbr`M`]) >>
     irule CL_ScB_mono >> qexists_tac `gg.nP` >> simp [])
  >> `CL_ScB (dd + x.nF) ctorE` by
    (qspecl_then [`dd + x.nF`,`CL_Expr_const (CL_ClassCtor_cv x).name M.lvls`,`M.ds ++ fws`] mp_tac CL_ScB_mkAppN >>
     impl_tac >- simp [CL_ScB_const] >>
     impl_tac >- (gen_tac >> PURE_REWRITE_TAC [MEM_APPEND] >> strip_tac >>
       FIRST [qpat_assum `!majarg. MEM majarg M.ds ==> _` (fn th => irule th) >> first_assum ACCEPT_TAC,
              qpat_assum `!y. MEM y fws ==> _` (fn th => irule th) >> first_assum ACCEPT_TAC]) >>
     simp [Abbr`ctorE`])
  >> qabbrev_tac `bodyE = CL_Expr_mkAppN (CL_ClassGen_motVar gg cls) (ibs ++ [ctorE])`
  >> `CL_ScB (dd + x.nF) bodyE` by
    (qspecl_then [`dd + x.nF`,`CL_ClassGen_motVar gg cls`,`ibs ++ [ctorE]`] mp_tac CL_ScB_mkAppN >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- (Q.X_GEN_TAC `barg` >> PURE_REWRITE_TAC [MEM_APPEND,listTheory.MEM] >> strip_tac >-
       (qspecl_then [`dd+x.nF`,`res`] mp_tac CL_ScB_getAppArgs >> impl_tac >- first_assum ACCEPT_TAC >>
        disch_then (qspec_then `barg` mp_tac) >> impl_tac >-
          (irule MEM_DROP_IMP >> qexists_tac `M.nPc` >> fs [Abbr`ibs`]) >> disch_then ACCEPT_TAC) >>
       metis_tac []) >> simp [Abbr`bodyE`])
  >> qspecl_then [`FST mpC`,`envC`,`psi`,`nds`,`dd`,`bodyE`,`TT`,
       `CL_Term_Term_liftN (dd - (gg.nP+s)) pd 0`] mp_tac CL_Model_denote_closeTelescope_read
  >> impl_tac >- first_assum ACCEPT_TAC
  >> impl_tac >- fs [CL_ScB_def]
  >> impl_tac >- metis_tac [CL_Expr_ErasedEq_rfl]
  >> impl_tac >- first_assum ACCEPT_TAC
  >> disch_then (qxchl [`bs`,`bb`] strip_assume_tac)
  >> `LENGTH xs = dd` by metis_tac [CL_Semantics_SpineFit_length_eq]
  >> `LENGTH gg.pre = dd` by simp [Abbr`dd`]
  >> `LENGTH pdms = dd` by metis_tac []
  >> `CL_Semantics_shiftE (dd - (gg.nP+s)) 0 (CL_Semantics_consList xs rho) =
      CL_Semantics_consList (TAKE (gg.nP+s) xs) rho` by
    (drule CL_Model_shiftE_consList >>
     disch_then (qspecl_then [`dd - (gg.nP+s)`,`0`,`[]`,`xs`,`rho`] mp_tac) >>
     `LENGTH xs - (dd - (gg.nP+s)) = gg.nP+s` by
       (qspecl_then [`LENGTH xs`,`dd`,`gg.nP+s`] mp_tac
         (numLib.DECIDE ``!n d k:num. n=d /\ k<d ==> n-(d-k)=k``) >>
        impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC) >>
     `dd - (gg.nP+s) <= LENGTH xs` by (simp [] >> intLib.ARITH_TAC) >> simp [CL_Semantics_consList_def])
  >> `L.Mem (CL_List_getD xs (gg.nP+s) (CL_SetTheory_pt L))
      (CL_Semantics_interp L (CL_Semantics_consList xs rho) (CL_Semantics_mkPisAV bs bb))` by
    (qpat_x_assum `CL_Term_Term_liftN _ pd 0 = CL_Semantics_mkPisAV bs bb`
       (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
     qspecl_then [`L`,`dd-(gg.nP+s)`,`pd`,`0`,`CL_Semantics_consList xs rho`] mp_tac CL_Semantics_interp_liftN >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     qpat_assum `CL_Semantics_shiftE _ _ _ = CL_Semantics_consList (TAKE _ xs) rho`
       (fn th => PURE_ONCE_REWRITE_TAC [th]) >> first_assum ACCEPT_TAC)
  >> `CL_Model_tgtRP pp c = dd` by fs [CL_Model_tgtRP_def, CL_BlockShape_rulePrefixAt_def]
  >> qabbrev_tac `fdms = CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j`
  >> `fdms = CL_Model_readOpenedDoms (FST mpC) envC psi dd fws` by
    simp [Abbr`fdms`,Abbr`fws`,CL_Model_tgtFdomsAV_def]
  >> `LENGTH fdms = x.nF` by simp [CL_Model_readOpenedDoms_length_eq]
  >> `LENGTH fs = x.nF` by metis_tac [CL_Semantics_SpineFit_length_eq]
  >> `LENGTH hs = LENGTH (CL_ClassCtor_recs x)` by
    fs [CL_Model_genIhdAV_def,LET_THM, pairTheory.UNCURRY]
  >> `LENGTH bs = x.nF + LENGTH (CL_ClassCtor_recs x)` by
    simp [Abbr`nds`]
  >> `LENGTH bs = LENGTH fs + LENGTH hs` by simp []
  >> `LENGTH (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) <= LENGTH (FST (SND R)).recCls` by
    (qspecl_then [`FF`,`env1`,`envC`,`pp`,`nb`,`pos`,`block`,`out`,`R`] mp_tac CL_Model_genRun_recCls_length >>
     qspecl_then [`FF`,`env1`,`envC`,`pp`,`nb`,`pos`,`block`,`out`,`R`] mp_tac CL_Model_genRun_lengths >> simp [])
  >> `CL_Semantics_SpineFit L (CL_Semantics_consList xs rho) bs (fs ++ hs)` by
    (drule CL_Model_spineFit_of_getD >>
     disch_then (qspecl_then [`CL_Semantics_consList xs rho`,`bs`,`fs++hs`] mp_tac) >>
     disch_then irule >> conj_tac >| [ALL_TAC,simp []] >> rpt strip_tac >>
     Cases_on `r < x.nF` >-
       (`r < LENGTH fws /\ r < LENGTH bs /\ r < LENGTH fdms /\ r < LENGTH fs` by simp [] >>
        `oEL r nds = SOME (CL_ClassGen_binder gg (EL r fws))` by
          simp [Abbr`nds`,oEL_THM,EL_APPEND1,EL_MAP] >>
        qpat_x_assum `!k nd. oEL k nds = SOME nd ==> _`
          (qspecl_then [`r`,`CL_ClassGen_binder gg (EL r fws)`] mp_tac) >>
        impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
        `CL_List_getD bs r CL_Term_instInhabitedTerm = a` by simp [CL_List_getD_def,CL_Option_getD_def] >>
        `EL r fdms = a` by
          (qpat_assum `fdms = CL_Model_readOpenedDoms _ _ _ _ _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
           qspecl_then [`FST mpC`,`envC`,`psi`,`dd`,`fws`,`r`] mp_tac CL_Model_readOpenedDoms_getElem >>
           impl_tac >- first_assum ACCEPT_TAC >> disch_then (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
           qpat_x_assum `CL_Verify_denote _ _ _ (dd+r) (CL_ClassGen_binder gg (EL r fws)) = SOME a` mp_tac >>
           simp [CL_ClassGen_binder_def, fvarTypeD_bridge, CL_Option_getD_def]) >>
        `CL_List_getD fdms r CL_Term_instInhabitedTerm = a` by
          simp [CL_List_getD_def, CL_Option_getD_def,oEL_THM] >>
        `TAKE r (fs ++ hs) = TAKE r fs` by simp [TAKE_APPEND1] >>
        `CL_List_getD (fs ++ hs) r (CL_SetTheory_pt L) = CL_List_getD fs r (CL_SetTheory_pt L)` by
          simp [CL_List_getD_def,oEL_THM,EL_APPEND1] >>
        drule CL_Semantics_FixKI_spineFit_getD_mem' >>
        disch_then (qspecl_then [`CL_Semantics_consList xs rho`,`fdms`,`fs`,`r`] mp_tac) >> simp []) >>
     `?l. r = x.nF + l` by (qexists_tac `r - x.nF` >> decide_tac) >>
     `l < LENGTH (CL_ClassCtor_recs x)` by decide_tac >>
     `?q. oEL l (CL_ClassCtor_recs x) = SOME q` by simp [oEL_THM] >>
     PairCases_on `q` >>
     qpat_x_assum `!l i t tele. oEL l (CL_ClassCtor_recs x) = SOME (i,t,tele) ==> (?ty. _) /\ _`
       (qspecl_then [`l`,`q0`,`q1`,`q2`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     `oEL (x.nF+l) nds = SOME ty'` by
       (simp [Abbr`nds`,oEL_THM,EL_APPEND2] >> fs [oEL_EQ_EL]) >>
     qpat_x_assum `!k nd. oEL k nds = SOME nd ==> _`
       (qspecl_then [`x.nF+l`,`ty'`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     `dd + (x.nF + l) = dd + x.nF + l` by REWRITE_TAC [ADD_ASSOC] >>
     qspecl_then [`L`] mp_tac CL_Model_genIhEntry_read >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`FST mpC`,`envC`,`FST mpC`] mp_tac) >>
     impl_tac >- fs [] >>
     impl_tac >- simp [] >>
     disch_then (qspecl_then [`psi`,`gg`,`FST (SND R)`,`c`,`j`,`l`,`q0`,`q1`,`q2`,`st`,`fws`,`res`,`ws`,`ty'`,`a`] mp_tac) >>
     rpt (impl_tac >- (first_assum ACCEPT_TAC ORELSE (simp [] >> decide_tac) ORELSE metis_tac [])) >>
     disch_then (qxchl [`qd`] strip_assume_tac) >>
     `?hv. oEL l hs = SOME hv` by simp [oEL_THM] >>
     `oEL (CL_Model_genRecIdx (FST (SND R)) q1) (FST (SND R)).recCls = SOME q1` by
       metis_tac [CL_Model_genRecIdx_spec] >>
     `CL_Model_classMotPos gg (CL_Model_genClsOf (FST (SND R)) (FST qd)) = gg.nP+st` by
       simp [CL_Model_classMotPos_def,CL_Model_genClsOf_def, CL_List_getD_def, CL_Option_getD_def] >>
     qpat_x_assum `!l q hv. oEL l (CL_Model_genIhdAV _ _ _ _ _ _ _) = SOME q ==> _`
       (qspecl_then [`l`,`qd`,`hv`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     `CL_List_getD (fs++hs) r (CL_SetTheory_pt L) = hv` by
       (simp [CL_List_getD_def,CL_Option_getD_def,oEL_THM,EL_APPEND2] >> fs [oEL_EQ_EL]) >>
     `r - LENGTH fs = l /\ LENGTH fs <= r` by decide_tac >>
     `LENGTH (TAKE l hs) = l` by simp [LENGTH_TAKE_EQ] >>
     `CL_List_getD bs r CL_Term_instInhabitedTerm = a` by fs [CL_List_getD_def,CL_Option_getD_def] >>
     qpat_x_assum `CL_List_getD bs r _ = a` mp_tac >> qpat_x_assum `a = _` SUBST_ALL_TAC >>
     qpat_x_assum `r = _` SUBST_ALL_TAC >> strip_tac >>
     simp [TAKE_APPEND2,CL_Semantics_consList_append,CL_Semantics_interp_liftN,CL_Model_shiftE_zero_consList])
  >> `CL_Semantics_SpineFit L rho (TAKE (gg.nP+s) pdms) (TAKE (gg.nP+s) xs)` by
    (drule CL_Model_spineFit_take >>
     disch_then (qspecl_then [`pdms`,`rho`,`xs`] mp_tac) >>
     disch_then (qspec_then `gg.nP+s` mp_tac) >> impl_tac >- (simp [] >> intLib.ARITH_TAC) >> simp [])
  >> `CL_Model_WellDenotedTy L (CL_Semantics_consList (TAKE (gg.nP+s) xs) rho) pd` by
    (drule CL_Model_blockRulePdomsAV_graded >>
     disch_then (qspecl_then [`envC`,`pp`,`CL_tgtRs out`,`FF`,`mpC`] mp_tac) >>
     disch_then (qspecl_then [`c`,`EL c (CL_tgtRs out)`,`psi`,`gg.nP+s`,`rho`,`TAKE (gg.nP+s) xs`] mp_tac) >>
     qpat_x_assum `Abbrev (pdms = _)` (fn th => assume_tac th >>
       REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     impl_tac >- simp [] >> fs [])
  >> `CL_Model_WellDenotedTy L (CL_Semantics_consList xs rho) (CL_Semantics_mkPisAV bs bb)` by
    (qpat_x_assum `CL_Term_Term_liftN _ pd 0 = CL_Semantics_mkPisAV bs bb`
       (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
     simp [CL_Model_WellDenotedTy_liftN] >> fs [])
  >> `LENGTH nds = x.nF + LENGTH (CL_ClassCtor_recs x)` by simp [Abbr`nds`]
  >> `?b0. CL_Verify_denote (FST mpC) envC psi (dd+x.nF) bodyE = SOME b0 /\
           bb = CL_Term_Term_liftN (LENGTH hs) b0 0` by
    (qspecl_then [`envC`,`psi`,`FST mpC`] mp_tac CL_Verify_denote_lift >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`dd+x.nF`,`bodyE`] mp_tac) >>
     impl_tac >- fs [CL_ScB_def] >>
     disch_then (qspec_then `dd + LENGTH nds` mp_tac) >>
     impl_tac >- simp [] >>
     disch_then (fn th => qpat_x_assum `CL_Verify_denote _ _ _ (dd + LENGTH nds) bodyE = SOME bb` (mp_tac o ONCE_REWRITE_RULE [th])) >>
     `dd + LENGTH nds - (dd + x.nF) = LENGTH hs` by fs [] >>
     pop_assum SUBST1_TAC >>
     Cases_on `CL_Verify_denote (FST mpC) envC psi (dd+x.nF) bodyE` >> simp [])
  >> qpat_x_assum `CL_Verify_denote (FST mpC) envC psi (dd+x.nF) bodyE = SOME b0`
       (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def])
  >> simp [Abbr`bodyE`]
  >> disch_then (qxchl [`fa`,`vs`] strip_assume_tac o MATCH_MP CL_Verify_denote_mkAppN_inv)
  >> `fa = CL_Term_Term_bvar (dd+x.nF-1-(gg.nP+sc))` by fs [CL_Verify_denote_fvar]
  >> `CL_Model_classMotPos gg cls = gg.nP+sc` by simp [CL_Model_classMotPos_def,CL_Option_getD_def]
  >> qabbrev_tac `sig0 = CL_Semantics_consList (xs++fs) rho`
  >> `CL_Semantics_interp L sig0 fa = CL_List_getD xs (CL_Model_classMotPos gg cls) (CL_SetTheory_pt L)` by
    (simp [Abbr`sig0`,CL_Semantics_interp_bvar] >>
     qspec_then `L` mp_tac CL_Model_consList_prefix_getD >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`xs`,`fs`,`rho`,`gg.nP+sc`] mp_tac) >>
     impl_tac >- (fs [] >> intLib.ARITH_TAC) >>
     `LENGTH fs + LENGTH xs - 1 - (gg.nP+sc) = LENGTH gg.slots + x.nF - (sc+1)` by (fs [] >> intLib.ARITH_TAC) >>
     pop_assum SUBST1_TAC >> simp [])
  >> `CL_Model_tgtB pp out c j = dd+x.nF` by simp [CL_Model_tgtB_def]
  >> `CL_Model_tgtEsAV pp out (FST mpC) envC psi c j =
      MAP (\e. CL_Option_getD (CL_Verify_denote (FST mpC) envC psi (dd+x.nF) e) CL_Term_instInhabitedTerm) ibs` by
    (`cc = cls` by metis_tac [] >> fs [Abbr`ibs`, Abbr`M`, CL_Model_tgtEsAV_def])
  >> `CL_Model_tgtMkAV pp out (FST mpC) envC psi c j =
      CL_Option_getD (CL_Verify_denote (FST mpC) envC psi (dd+x.nF) ctorE) CL_Term_instInhabitedTerm` by
    (`cc = cls` by metis_tac [] >> fs [Abbr`ctorE`,Abbr`fws`,Abbr`M`,CL_Model_tgtMkAV_def])
  >> `vs = CL_Model_tgtEsAV pp out (FST mpC) envC psi c j ++ [CL_Model_tgtMkAV pp out (FST mpC) envC psi c j]` by
    (drule CL_Model_denoteSpine_eq_map >> disch_then SUBST1_TAC >> ASM_REWRITE_TAC [MAP_APPEND, MAP] >> simp [])
  >> `CL_Semantics_interp L (CL_Semantics_consList (fs++hs) (CL_Semantics_consList xs rho)) bb =
      FOLDL (CL_SetTheory_app L) (CL_List_getD xs (CL_Model_classMotPos gg cls) (CL_SetTheory_pt L))
       (MAP (CL_Semantics_interp L sig0) (CL_Model_tgtEsAV pp out (FST mpC) envC psi c j) ++
        [CL_Semantics_interp L sig0 (CL_Model_tgtMkAV pp out (FST mpC) envC psi c j)])` by
    (simp [CL_Semantics_consList_append,CL_Semantics_interp_liftN,CL_Model_shiftE_zero_consList,
           CL_Semantics_interp_mkAppN_foldl,MAP_APPEND] >>
     qunabbrev_tac `sig0` >> fs [CL_Semantics_consList_append, CL_Semantics_interp_bvar] >>
     qspec_then `L` mp_tac CL_Model_consList_prefix_getD >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`xs`,`fs`,`rho`,`gg.nP+sc`] mp_tac) >>
     impl_tac >- (fs [] >> intLib.ARITH_TAC) >>
     `LENGTH fs + LENGTH xs - 1 - (gg.nP+sc) = LENGTH gg.slots + x.nF - (sc+1)` by (fs [] >> intLib.ARITH_TAC) >>
     pop_assum SUBST1_TAC >> simp [CL_Semantics_consList_append])
  >> conj_tac
  >- (drule CL_Model_foldl_app_mem_mkPisAV >>
      disch_then (qspecl_then [`bb`,`bs`,`CL_Semantics_consList xs rho`,`fs++hs`,
        `CL_List_getD xs (gg.nP+s) (CL_SetTheory_pt L)`] mp_tac) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      `cc = cls` by metis_tac [] >> fs [])
  >- (drule CL_Model_isTy_of_wdTy_mkPisAV >>
      disch_then (qspecl_then [`bb`,`bs`,`CL_Semantics_consList xs rho`,`fs++hs`] mp_tac) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      `cc = cls` by metis_tac [] >> fs [])
  end
QED
