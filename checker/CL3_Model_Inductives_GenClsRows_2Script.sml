Theory CL3_Model_Inductives_GenClsRows_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_Positivity CL_Semantics_Interp_1 CLT_Kernel_Env
  CL_Semantics_WellDenoted_1 CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr
  CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck
  CLT_Semantics_Interp CL_Verify_Denote_IndFrame_1 CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Semantics_WellDenoted
  CLT_Kernel_ExprOps CL_Verify_Denote_Inst_1 CL_Verify_Denote_ErasedEq_1 CLT_Semantics_Tower_TowerKit
  CLT_Term_Subst CLT_SetTheory_Core CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CL_Model_Env_EnvModel_1
  CL_Verify_Subst_1 CLT_Verify_Shift CLT_Model_Currency CLT_Verify_Denote CLT_SetTheory_Derive_TypeU
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Model_Inductives_DeclNative_1 CL3_Verify_Inductives_GenDepth_1
  CL3_Verify_Inductives_GenDepth_2 CL3_Verify_Inductives_GenDepth_3 CL3_Model_Inductives_GenClsMinor_1
  CL3_Model_Inductives_GenClsMinor_2 CL3_Model_Inductives_GenClsMinor_3 CL3_Model_Inductives_GenClsMinor_4
  CL3_Model_Inductives_GenClsMinor_5 CL3_Model_Inductives_GenClsMinor_6 CL3_Kernel_Inductives_GenRec_1
  CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Inductives_GenClsSem_1 CL3_Model_Inductives_GenClsSem_2
  CL3_Model_Inductives_GenClsSem_3 CL3_Model_Inductives_GenClsSem_4 CL3_Model_Inductives_GenClsSem_5
  CL3_Model_Inductives_GenClsSem_6 CL3_Model_Inductives_GenClsSem_7 CL3_Model_Inductives_GenClsSem_8
  CL3_Model_Inductives_GenClsSem_9 CL3_Model_Inductives_GenClsSem_10 CL3_Model_Inductives_GenClsSem_11
  CL3_Model_Inductives_GenClsSem_12 CL3_Model_Inductives_GenRecAssembly_1 CL3_Model_Inductives_GenRecAssembly_2
  CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3
  CL3_Model_Inductives_BlockRecMem_4 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_GenRecRules_1 CL3_Model_Inductives_GenRecRules_2 CL3_Model_Inductives_GenRecRules_3
  CL3_Model_Inductives_GenRecRules_4 CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_6
  CL3_Model_Inductives_GenRecRules_7 CL3_Model_Inductives_GenRecRules_8 CL3_Model_Inductives_GenRecRules_9
  CL3_Model_Inductives_GenRecRules_10 CL3_Model_Inductives_GenRecRules_11 CL3_Model_Inductives_GenRecRules_12
  CL3_Model_Inductives_GenRecRules_13 CL3_Model_Inductives_GenRecRules_14 CL3_Model_Inductives_GenRecRules_15
  CL3_Model_Inductives_GenRecRules_16 CL3_Model_Inductives_GenRecRules_17 CL3_Model_Inductives_GenRecRules_18
  CL3_Model_Inductives_GenRecRules_19 CL3_Model_Inductives_GenRecRules_20 CL3_Model_Inductives_GenRecRules_21
  CL3_Model_Inductives_GenRecRules_22 CL3_Model_Inductives_GenRecRules_23 CL3_Model_Inductives_GenRecRules_24
  CL3_Model_Inductives_GenRecRules_25 CL3_Model_Inductives_GenRecRules_26 CL3_Model_Inductives_GenRecRules_27
  CL3_Model_Inductives_GenRecRules_28 CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2
  CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5
  CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8
  CL3_Model_Inductives_TargetIhData_1 CL3_Model_Inductives_TargetIhData_2 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_4 CL3_Model_Inductives_BlockRecPreRun_5
  CL3_Model_Inductives_BlockRecPreRun_6 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_8 CL3_Model_Inductives_BlockRecPreRun_9
  CL3_Model_Inductives_BlockRecPreRun_10 CL3_Model_Inductives_BlockRecPreRun_11
  CL3_Model_Inductives_BlockRecPreRun_12 CL3_Model_Inductives_BlockRecPreRun_13
  CL3_Model_Inductives_BlockRecPreRun_14 CL3_Model_Inductives_BlockRecPreRun_15
  CL3_Model_Inductives_BlockRecPreRun_16 CL3_Model_Inductives_BlockRecPreRun_17
  CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_Inductives_ClassGenMinorSyn_1
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Model_Inductives_ClassGenMinor_1 CL3_Model_Inductives_GenClsRows_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Both tiers define the same free-variable type accessor. *)
Theorem genMinorTower_fvarTypeD[local]:
  !e. CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD e = CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD e
Proof
  Cases >> simp [CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def,
                 CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.Model.genMinorTower  Model_Inductives_GenClsRows.lean:80 *)
Theorem CL_Model_genMinorTower:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R) ==>
    CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
    (!(mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL j (CL_tgtRs out) = SOME r ==>
          (!(i:num) (ctor:CL_ConstantVal # num).
             oEL i (SND (SND (SND r))) = SOME ctor ==>
             (?(iT:CL_Name). CL_Env_findQ envC (FST ctor).name = SOME (CL_ConstantInfo_ctorInfo (FST ctor) (CL_tgtMajorsOf out j).nPc (SND ctor) iT)))) ==>
       (!(psi:CL_Name -> num) (c:num) (j:num).
          c < LENGTH (CL_tgtRs out) ==>
          j < CL_Model_blockRecNCt (CL_tgtRs out) c ==>
          (?(bs:CL_Term_Term list) (b:CL_Term_Term).
             LENGTH (CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j) <= LENGTH bs /\
             TAKE (LENGTH (CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j)) bs = CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j /\
             (!(rho:num -> 'V) (xs:'V list).
                CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) xs ==>
                CL_Semantics_WellDenoted L (CL_Semantics_consList xs rho) (CL_Semantics_mkPisAV bs b))))))
Proof
  rpt strip_tac >>
  qspecl_then [`FF`,`env1`,`envC`,`pp`,`nb`,`pos`,`block`,`out`,`R`]
    mp_tac CL_Model_genMinorSetup >>
  ntac 4 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`c`,`j`] mp_tac) >>
  ntac 2 (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
  qspec_then `L` mp_tac CL_Model_genRun_binders >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`FF`,`env1`,`envC`,`pp`,`nb`,`pos`,`block`,`out`,`R`] mp_tac) >>
  ntac 3 (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `mpC` mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`psi`,`c`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `oEL c (CL_tgtRs out) = SOME (EL c (CL_tgtRs out))` by simp [oEL_THM] >>
  qspec_then `L` mp_tac CL_Model_recStage_tyPis >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`envC`,`mpC`] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`pp`,`CL_tgtRs out`,`FF`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`c`,`EL c (CL_tgtRs out)`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `psi` mp_tac) >> strip_tac >>
  qabbrev_tac `gg = CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out R` >>
  qabbrev_tac `fld = CL_Model_tgtFieldFvs pp out c j` >>
  qabbrev_tac `d = LENGTH gg.pre` >>
  qabbrev_tac `k = gg.nP + s` >>
  qabbrev_tac `pds = CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c` >>
  qabbrev_tac `fds = CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j` >>
  qabbrev_tac `clm = CL_List_getD gg.cls cls CL_instInhabitedTargetMajor` >>
  qabbrev_tac `bodym = CL_Expr_mkAppN (CL_ClassGen_motVar gg cls)
      (DROP clm.nPc (CL_Expr_getAppArgs res) ++
       [CL_Expr_mkAppN (CL_Expr_const (CL_ClassCtor_cv x).name clm.lvls) (clm.ds ++ fld)])` >>
  `d = gg.nP + LENGTH gg.slots` by
    (qunabbrev_tac `d` >>
     qspec_then `gg` mp_tac CL_ClassGen_prefixBinders_scoped >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `(gg:CL_ClassGen).pre` mp_tac) >> fs [CL_ClassGenScoped_def]) >>
  qpat_x_assum `CL_ClassGenScoped gg` (strip_assume_tac o REWRITE_RULE [CL_ClassGenScoped_def]) >>
  `s < LENGTH gg.slots` by (qpat_x_assum `oEL s gg.slots = _` mp_tac >> simp [oEL_THM] >> rw []) >>
  `k < d /\ gg.nP <= d` by (qunabbrev_tac `k` >> decide_tac) >>
  `CL_BlockShape_rulePrefixAt pp c <= CL_BlockShape_majorIdxAt pp c` by
    metis_tac [CL_Model_blockRecHrPle] >>
  `!i q. oEL i fvs = SOME q ==>
      ?pd. oEL i (CL_Model_blockRecRdsAV (FST mpC) envC pp (CL_tgtRs out) psi c) = SOME pd /\
           CL_Verify_denote (FST mpC) envC psi i (CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD q) = SOME pd` by
    (rpt strip_tac >>
     qpat_assum `CL_openPisAtFvars _ _ 0 = SOME (fvs,oo)` (fn th =>
       qpat_assum `CL_openPisAtFvars _ _ 0 = SOME (_,concl)` (fn th' =>
         mp_tac (TRANS (SYM th) th'))) >>
     simp [] >> strip_tac >>
     qpat_assum `!j x. oEL j _ = SOME x ==> ?pd. oEL j (CL_Model_blockRecRdsAV _ _ _ _ _ _) = SOME pd /\ _`
       (qspecl_then [`i`,`q`] mp_tac) >> fs [genMinorTower_fvarTypeD]) >>
  `LENGTH fvs = CL_BlockShape_majorIdxAt pp c + 1` by
    metis_tac [CL_Verify_openPisAtFvars_length] >>
  `?y. oEL k fvs = SOME y` by
    (`k < LENGTH fvs` by decide_tac >> simp [oEL_THM]) >>
  `CL_Expr_ErasedEq (CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD y) TT` by
    (qpat_x_assum `!i x nd. oEL i _ = SOME x ==> _` (qspecl_then [`k`,`y`,`TT`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- (qpat_assum `oEL k gg.pre = SOME TT` (strip_assume_tac o REWRITE_RULE [oEL_EQ_EL]) >>
                  simp [oEL_EQ_EL, EL_APPEND1] >> decide_tac) >> simp [genMinorTower_fvarTypeD]) >>
  qpat_x_assum `!j x. oEL j fvs = _ ==> ?pd. _` (qspecl_then [`k`,`y`] mp_tac) >>
  simp [] >> strip_tac >>
  `CL_Verify_denote (FST mpC) envC psi k TT = SOME pd` by
    (qspecl_then [`FST mpC`,`envC`,`psi`,`CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD y`,`TT`] mp_tac CL_Verify_denote_erasedEq >>
     simp [] >> disch_then (qspec_then `k` mp_tac) >> simp []) >>
  `CL_List_getD pds k CL_Term_instInhabitedTerm = pd` by
    (qunabbrev_tac `pds` >> simp [CL_Model_blockRulePdomsAV_def, CL_List_getD_def] >>
     qpat_assum `oEL k (CL_Model_blockRecRdsAV _ _ _ _ _ _) = SOME pd`
       (strip_assume_tac o REWRITE_RULE [oEL_EQ_EL]) >>
     simp [oEL_THM, LENGTH_TAKE_EQ, EL_TAKE, CL_Option_getD_def]) >>
  `CL_Verify_denote (FST mpC) envC psi d TT =
     SOME (CL_Term_Term_liftN (d - k) pd 0)` by
    (qspecl_then [`envC`,`psi`,`FST mpC`] mp_tac CL_Verify_denote_lift >>
     impl_tac >- metis_tac [CL_Model_EnvModel_acval_closed] >>
     disch_then (qspecl_then [`k`,`TT`] mp_tac) >>
     impl_tac >- fs [CL_ScB_def] >>
     disch_then (qspec_then `d` mp_tac) >>
     impl_tac >- decide_tac >> simp []) >>
  `CL_ScB d x.tyD /\ CL_ScB (d + x.nF) x.tyN` by
    metis_tac [CL_ScB_mono, arithmeticTheory.LESS_EQ_ADD, arithmeticTheory.LESS_EQ_TRANS] >>
  drule_all CL_ScB_openPis >> strip_tac >>
  `!i. i < x.nF ==> CL_ScB (d + x.nF) (EL i fld)` by
    (rpt strip_tac >> qpat_x_assum `!k x. oEL k fld = _ ==> _` (qspecl_then [`i`,`EL i fld`] mp_tac) >>
     simp [oEL_THM] >> strip_tac >> simp [] >> irule CL_ScB_fvar >> simp []) >>
  `!a. MEM a fld ==> CL_ScB (d + x.nF) a` by metis_tac [MEM_EL] >>
  `!i. i < x.nF ==> CL_ScB (d + x.nF) (CL_List_getD ws i CL_instInhabitedExpr)` by
    (qspecl_then [`d+x.nF`,`fld`,`x.tyN`,`ws`] mp_tac CL_ScB_targetPiDomsWith_getD >>
     ntac 3 (impl_tac >- first_assum ACCEPT_TAC) >> simp []) >>
  `!l ty. oEL l ihs = SOME ty ==> CL_ScB (d + x.nF + l) ty` by
    (rpt strip_tac >>
     `l < LENGTH (CL_ClassCtor_recs x)` by (qpat_x_assum `oEL l ihs = _` mp_tac >> simp [oEL_THM] >> rw []) >>
     `?i t tele. oEL l (CL_ClassCtor_recs x) = SOME (i,t,tele)` by
       (Cases_on `EL l (CL_ClassCtor_recs x)` >> Cases_on `r` >> simp [oEL_THM]) >>
     qpat_x_assum `!l i t tele. oEL l _ = _ ==> _` (qspecl_then [`l`,`i`,`t`,`tele`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     `i < x.nF` by
       (`MEM (i,t,tele) (CL_ClassCtor_recs x)` by
          (simp [MEM_EL] >> qexists_tac `l` >> fs [oEL_EQ_EL]) >>
        qpat_x_assum `MEM (i,t,tele) _` (mp_tac o REWRITE_RULE [CL_ClassCtor_recs_def]) >>
        disch_then (mp_tac o MATCH_MP CL_ClassGen_recs_mem) >> simp []) >>
     `gg.nP + st < d + x.nF + l` by (qunabbrev_tac `k` >> decide_tac) >>
     `CL_ScB (d+x.nF+l) (CL_List_getD ws i CL_instInhabitedExpr)` by
       (irule CL_ScB_mono >> qexists_tac `d+x.nF` >> simp [LESS_EQ_ADD]) >>
     `CL_ScB (d+x.nF+l) (CL_List_getD fld i CL_instInhabitedExpr)` by
       (simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM] >>
        irule CL_ScB_mono >> qexists_tac `d+x.nF` >> simp [LESS_EQ_ADD]) >>
     qpat_assum `oEL l ihs = SOME ty''` (fn th =>
       qpat_assum `oEL l ihs = SOME ty'`
         (SUBST_ALL_TAC o REWRITE_RULE [SOME_11] o TRANS (SYM th))) >>
     qspecl_then [`gg`,`t`,`tele`,`st`,`CL_List_getD ws i CL_instInhabitedExpr`,
                   `CL_List_getD fld i CL_instInhabitedExpr`,`d+x.nF+l`,`ty'`] mp_tac
       CL_Model_genIhTy_scb >>
     ntac 5 (impl_tac >- (first_assum ACCEPT_TAC ORELSE fs [])) >> simp []) >>
  `!p. MEM p (MAP (CL_ClassGen_binder gg) fld ++ ihs) ==> CL_Expr_looseBVarsBounded 0 p` by
    (simp [MEM_APPEND, MEM_MAP] >> rpt strip_tac >-
       (qpat_x_assum `MEM _ fld` (mp_tac o REWRITE_RULE [MEM_EL]) >> strip_tac >>
        qpat_x_assum `!k x. oEL k fld = _ ==> _` (qspecl_then [`n`,`EL n fld`] mp_tac) >>
        simp [oEL_THM] >> strip_tac >> fs [CL_ClassGen_binder_def, CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def, CL_ScB_def]) >>
     qpat_x_assum `MEM p ihs` (mp_tac o REWRITE_RULE [MEM_EL]) >> strip_tac >>
     qpat_x_assum `!l ty. oEL l ihs = SOME ty ==> _` (qspecl_then [`n`,`p`] mp_tac) >>
     fs [oEL_THM, CL_ScB_def]) >>
  `CL_ScB (d + x.nF) bodym` by
    (qunabbrev_tac `bodym` >> qunabbrev_tac `clm` >> irule CL_ScB_mkAppN >> rpt conj_tac
     >~ [`CL_ScB _ (CL_ClassGen_motVar _ _)`] >-
       (drule CL_ClassGen_motVar_eq >> disch_then (fn th => simp [th]) >>
        irule CL_ScB_fvar >> simp [CL_ScB_sort] >> qunabbrev_tac `k` >> decide_tac) >>
     simp [MEM_APPEND] >> qx_gen_tac `arg` >> strip_tac >-
       (drule MEM_DROP_IMP >> strip_tac >>
        qpat_assum `CL_ScB _ res` (mp_tac o MATCH_MP CL_ScB_getAppArgs) >>
        disch_then (qspec_then `arg` mp_tac) >> fs []) >>
     qpat_x_assum `arg = CL_Expr_mkAppN _ _` SUBST_ALL_TAC >>
     irule CL_ScB_mkAppN >> simp [CL_ScB_const, MEM_APPEND] >> qx_gen_tac `ca` >> strip_tac >-
       (irule CL_ScB_mono >> qexists_tac `gg.nP` >> conj_tac
        >~ [`_ <= _`] >- decide_tac >>
        qpat_assum `!c e. MEM e (CL_List_getD gg.cls c CL_instInhabitedTargetMajor).ds ==> _`
          (qspecl_then [`cls`,`ca`] mp_tac) >> fs []) >>
     qpat_x_assum `!a. MEM a fld ==> CL_ScB _ a` (qspec_then `ca` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> simp []) >>
  `?bs b. CL_Term_Term_liftN (d - k) pd 0 = CL_Semantics_mkPisAV bs b /\
      LENGTH bs = LENGTH (MAP (CL_ClassGen_binder gg) fld ++ ihs) /\
      (!r nd. oEL r (MAP (CL_ClassGen_binder gg) fld ++ ihs) = SOME nd ==>
         ?a. oEL r bs = SOME a /\ CL_Verify_denote (FST mpC) envC psi (d+r) nd = SOME a)` by
    (qspecl_then [`FST mpC`,`envC`,`psi`,`MAP (CL_ClassGen_binder gg) fld ++ ihs`,
                 `d`,`bodym`,`TT`,`CL_Term_Term_liftN (d-k) pd 0`]
      mp_tac CL_Model_denote_closeTelescope_read >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- fs [CL_ScB_def] >>
     impl_tac >- (qunabbrev_tac `bodym` >> simp [CL_Expr_ErasedEq_rfl]) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     strip_tac >> qexistsl_tac [`bs`,`b`] >> simp []) >>
  `LENGTH bs = x.nF + LENGTH (CL_ClassCtor_recs x)` by fs [] >>
  `CL_Model_tgtRP pp c = d` by fs [CL_Model_tgtRP_def, CL_BlockShape_rulePrefixAt_def] >>
  `LENGTH fds = x.nF` by
    (qunabbrev_tac `fds` >> simp [CL_Model_tgtFdomsAV_def, CL_Model_readOpenedDoms_length_eq]) >>
  qexistsl_tac [`bs`,`b`] >> simp [] >> conj_tac >-
    (simp [LIST_EQ_REWRITE, LENGTH_TAKE_EQ] >> qx_gen_tac `r` >> strip_tac >>
     `r < LENGTH fld` by simp [] >>
     qpat_x_assum `!r nd. oEL r _ = SOME nd ==> _`
       (qspecl_then [`r`,`CL_ClassGen_binder gg (EL r fld)`] mp_tac) >>
     impl_tac >- simp [oEL_THM, EL_APPEND1, EL_MAP] >> strip_tac >>
     `EL r bs = a` by fs [oEL_THM] >>
     qunabbrev_tac `fds` >>
     simp [CL_Model_tgtFdomsAV_def, CL_Model_readOpenedDoms_getElem, EL_TAKE,
           CL_ClassGen_binder_def, CL_Option_getD_def] >>
     fs [CL_ClassGen_binder_def, genMinorTower_fvarTypeD] >>
     qpat_x_assum `CL_Verify_denote _ _ _ (d+r) (CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD (EL r fld)) = SOME a`
       mp_tac >> simp []) >>
  rpt strip_tac >>
  `LENGTH pds = d` by
    (qunabbrev_tac `pds` >> metis_tac [CL_Model_blockRulePdomsAV_length]) >>
  `LENGTH xs = d` by
    (qspec_then `L` mp_tac CL_Semantics_SpineFit_length_eq >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`pds`,`rho`,`xs`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> simp []) >>
  `CL_Semantics_shiftE (d-k) 0 (CL_Semantics_consList xs rho) =
      CL_Semantics_consList (TAKE k xs) rho` by
    (`LENGTH xs - (d-k) = k` by decide_tac >>
     qspec_then `L` mp_tac CL_Model_shiftE_consList >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`d-k`,`0`,`[]`,`xs`,`rho`] mp_tac) >>
     impl_tac >- simp [] >> impl_tac >- decide_tac >>
     qpat_x_assum `LENGTH xs - (d-k) = k` (fn eq =>
       disch_then (ACCEPT_TAC o REWRITE_RULE [CL_Semantics_consList_def, eq]))) >>
  `CL_Semantics_SpineFit L rho (TAKE k pds) (TAKE k xs)` by
    (qspec_then `L` mp_tac CL_Model_spineFit_take >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`pds`,`rho`,`xs`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `k` mp_tac) >>
     impl_tac >- decide_tac >> simp []) >>
  `CL_Model_WellDenotedTy L (CL_Semantics_consList (TAKE k xs) rho) pd` by
    (qspec_then `L` mp_tac CL_Model_blockRulePdomsAV_graded >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`envC`,`pp`,`CL_tgtRs out`,`FF`,`mpC`] mp_tac) >>
     impl_tac >- simp [] >> impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`c`,`EL c (CL_tgtRs out)`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`psi`,`k`] mp_tac) >>
     impl_tac >- decide_tac >>
     disch_then (qspecl_then [`rho`,`TAKE k xs`] mp_tac) >>
     qpat_x_assum `Abbrev (pds = _)`
       (fn th => REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     impl_tac >- first_assum ACCEPT_TAC >> simp []) >>
  qpat_assum `CL_Term_Term_liftN (d-k) pd 0 = CL_Semantics_mkPisAV bs b`
    (fn th => REWRITE_TAC [GSYM th]) >>
  qpat_assum `CL_SetTheory L` (fn th =>
    qspecl_then [`L`,`d-k`,`pd`,`0`,`CL_Semantics_consList xs rho`]
      (fn imp => REWRITE_TAC [MATCH_MP imp th]) CL_Semantics_WellDenoted_liftN) >>
  qpat_assum `CL_Semantics_shiftE (d-k) 0 (CL_Semantics_consList xs rho) = _`
    (fn th => REWRITE_TAC [th]) >>
  fs [CL_Model_WellDenotedTy_def]
QED
