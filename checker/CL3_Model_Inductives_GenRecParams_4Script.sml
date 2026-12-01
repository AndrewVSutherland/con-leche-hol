Theory CL3_Model_Inductives_GenRecParams_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Prelude CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error
  CLT3_Kernel_Inductives_StructParts CL_Semantics_Tower_TowerKit_1 CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT_Term_Syntax CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_ClassRead
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck CL_Verify_Denote_IndFrame_1 CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CL_Verify_Denote_ErasedEq_1
  CLT_Semantics_Tower_TowerKit CLT3_Kernel_Inductives_BlockInstall CLT_Kernel_Level CL_Model_OpenedCtx_1
  CLT_Semantics_Sat CLT_SetTheory_Core CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CL_Verify_Subst_1
  CLT_Verify_Denote CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2
  CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5
  CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8
  CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Model_Inductives_DeclNative_1 CL3_Model_Inductives_NestPosOut_1 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Verify_Inductives_RecCheckRun_1 CL3_Verify_Inductives_RecCheckRun_2
  CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_GenRecStage_1
  CL3_Model_Inductives_GenRecStage_2 CL3_Model_Inductives_GenRecStage_3 CL3_Model_Inductives_BlockRecMem_1
  CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4
  CL3_Verify_Inductives_GenRecScoped_1 CL3_Verify_Inductives_GenRecScoped_2
  CL3_Verify_Inductives_GenRecScoped_3 CL3_Verify_Inductives_GenRecScoped_4
  CL3_Verify_Inductives_GenRecScoped_5 CL3_Model_Inductives_BlockRecTyShapeRun_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Kernel_Inductives_BlockShape_1 CL3_Kernel_CheckerBase_1
  CL3_Model_Inductives_GenRecParams_1 CL3_Model_Inductives_GenRecParams_2 CL3_Model_Inductives_GenRecParams_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality genParams_oEL_take:
  !i n (l:'a list). i < n ==> oEL i (TAKE n l) = oEL i l
Proof
  rw[oEL_THM, LENGTH_TAKE_EQ] >>
  rpt IF_CASES_TAC >> fs[EL_TAKE] >> decide_tac
QED

(* The T2 and T3 copies of fvarTypeD have the same defining equations. *)
Triviality genParams_binder_fvarTypeD:
  !g e. CL_ClassGen_binder g e = CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD e
Proof
  rpt gen_tac >> Cases_on `e` >>
  simp[CL_ClassGen_binder_def, CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def,
       CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.Model.genParams_fit_run  Model_Inductives_GenRecParams.lean:120 *)
Theorem CL_Model_genParams_fit_run:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (envI:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
       (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
          CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv envI) envI (CL_mkFEnv envC) pp nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
          CL_ClassGenScoped (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv envI) envI (CL_mkFEnv envC) pp nb pos block out R) ==>
          CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
          (!(dR:'V CL_Model_BlockData).
             CL_Model_BlockMembersRun L envC (FST mpC) dR pp ==>
             (!(c:num).
                c < LENGTH (CL_tgtRs out) ==>
                (!(psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list).
                   CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) xs ==>
                   CL_Semantics_SpineFit L rho (CL_Model_BlockData_params dR psi) (TAKE dR.nP xs))))))
Proof
  rpt strip_tac >>
  `LENGTH (CL_tgtRs out) = LENGTH pp.recs` by
    (qpat_assum `CL_RecStageG _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_RecStageG_def]) >>
     qpat_assum `CL_RecStage _ _ _ _ _ _` (strip_assume_tac o ONCE_REWRITE_RULE [CL_RecStage_def]) >>
     first_assum ACCEPT_TAC) >>
  `?rc. oEL c pp.recs = SOME rc` by
    (qexists_tac `EL c pp.recs` >> simp[oEL_EQ_EL] >> decide_tac) >>
  qspecl_then [`FF`, `envI`, `envC`, `pp`, `nb`, `pos`, `block`, `out`, `R`]
    mp_tac CL_Model_genRecRun_at >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`c`, `rc`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then strip_assume_tac >>
  qabbrev_tac `g = CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv envI) envI
                    (CL_mkFEnv envC) pp nb pos block out R` >>
  `?r. oEL c (CL_tgtRs out) = SOME r /\ FST r = cvG` by
    (qpat_assum `oEL c out = SOME _`
       (strip_assume_tac o REWRITE_RULE [oEL_EQ_EL]) >>
     qexists_tac `(\(t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       (FST t, SND (SND t), (FST (SND t)).nIdx, (FST (SND t)).ctors)) (EL c out)` >>
     qpat_x_assum `_ = EL c out` (assume_tac o GSYM) >>
     simp[CL_tgtRs_def, oEL_EQ_EL, EL_MAP]) >>
  qspecl_then [`L`] mp_tac CL_Model_recStage_tyPis >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`envC`, `mpC`] mp_tac) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`pp`, `CL_tgtRs out`, `FF`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`c`, `r`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `psi` strip_assume_tac) >>
  `pp.nP <= CL_BlockShape_rulePrefixAt pp c` by
    (`CL_BlockShape_rulePrefixAt pp c = rc.rP` by
       (qpat_assum `oEL c pp.recs = SOME rc` (mp_tac o MATCH_MP CL_recShape_at) >> simp[]) >>
     `g.nP = pp.nP` by simp[Abbr`g`, CL_GenRecRun_g_def, CL_genRecGen_def] >>
     qpat_assum `CL_ClassRecTyRun _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_ClassRecTyRun_def]) >>
     decide_tac) >>
  (* Open the generated recursor and compare its parameter prefix. *)
  rename1 `CL_ClassRecTyRun _ _ _ g _ rc cc cvG gty` >>
  `CL_classGenRecTy g cc = SOME gty /\ cvG.type = gty` by
    (qpat_assum `CL_ClassRecTyRun _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_ClassRecTyRun_def]) >>
     simp[]) >>
  qspecl_then [`g`] mp_tac CL_classGenRecTy_spec >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`cc`, `gty`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then strip_assume_tac >>
  qabbrev_tac `nds = g.pre ++ MAP (CL_ClassGen_binder g) ifs ++ [maj]` >>
  qabbrev_tac `body = CL_Expr_mkAppN (CL_ClassGen_motVar g cc)
                          (ifs ++ [CL_Expr_fvar (LENGTH g.pre + LENGTH ifs) maj])` >>
  qspecl_then [`nds`, `0`, `body`, `cvG.type`] mp_tac
    CL_Model_open_of_erasedEq_closeTelescope >>
  ntac 3 (impl_tac >- simp[CL_Expr_ErasedEq_rfl]) >>
  disch_then strip_assume_tac >>
  `g.nP = pp.nP /\ g.params = (FST (SND (SND R))).params` by
    simp[Abbr`g`, CL_GenRecRun_g_def, CL_genRecGen_def] >>
  `LENGTH g.params = pp.nP /\ CL_ClassGen_prefixBinders g = SOME g.pre` by
    (qpat_assum `CL_ClassGenScoped _`
       (strip_assume_tac o REWRITE_RULE [CL_ClassGenScoped_def]) >> simp[]) >>
  `LENGTH g.pre = pp.nP + LENGTH g.slots` by
    (qspecl_then [`g`] mp_tac CL_ClassGen_prefixBinders_scoped >> simp[]) >>
  rename1 `CL_openPisAtFvars (LENGTH nds) cvG.type 0 = SOME (fvsG, restG)` >>
  `pp.nP <= LENGTH nds` by (simp[Abbr`nds`] >> decide_tac) >>
  `CL_BlockShape_rulePrefixAt pp c <= CL_BlockShape_majorIdxAt pp c` by
    (qspecl_then [`envC`,`pp`,`CL_tgtRs out`,`FF`] mp_tac CL_Model_blockRecHrPle >>
     simp[] >> disch_then irule >> first_assum ACCEPT_TAC) >>
  `pp.nP <= CL_BlockShape_majorIdxAt pp c + 1` by decide_tac >>
  `CL_openPisAtFvars (CL_BlockShape_majorIdxAt pp c + 1) cvG.type 0 = SOME (fvs,concl)` by
    (qpat_assum `FST r = cvG` (fn eq =>
       qpat_assum `CL_openPisAtFvars _ (FST r).type 0 = SOME (fvs,concl)`
         (ACCEPT_TAC o REWRITE_RULE [eq]))) >>
  `TAKE pp.nP fvs = TAKE pp.nP fvsG` by
    (qspecl_then [`pp.nP`, `CL_BlockShape_majorIdxAt pp c + 1`, `cvG.type`, `0`, `fvs`, `concl`]
         mp_tac CL_openPisAtFvars_prefix >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >>
     qspecl_then [`pp.nP`, `LENGTH nds`, `cvG.type`, `0`, `fvsG`, `restG`]
         mp_tac CL_openPisAtFvars_prefix >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     qpat_assum `CL_openPisAtFvars pp.nP cvG.type 0 = SOME _`
       (fn th => ONCE_REWRITE_TAC [th]) >> simp[]) >>
  (* Read the parameters from the first former. *)
  qspecl_then [`CL_CheckMode_verified`, `FF`, `envI`, `envC`, `pp`, `nb`, `pos`, `block`, `out`, `R`]
    mp_tac CL_genRun_ctx >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then strip_assume_tac >>
  `oEL 0 (CL_BlockShape_formers pp) = SOME cvTa0` by
    (Cases_on `CL_BlockShape_formers pp` >> fs[CLT3_PreludeTheory.CL_List_headQ_def, oEL_def]) >>
  `dR.nP = pp.nP /\ CL_Model_FormerData L envC (FST mpC) cvTa0
             (dR.nP + CL_Model_BlockData_nIdxAt dR 0) dR.resSort (dR.ppsM 0)` by
    (qpat_assum `CL_Model_BlockMembersRun _ _ _ _ _`
       (strip_assume_tac o ONCE_REWRITE_RULE [CL_Model_BlockMembersRun_def]) >>
     simp[] >>
     qpat_assum `!m cv. oEL m (CL_BlockShape_formers pp) = SOME cv ==> _`
       (qspecl_then [`0`, `cvTa0`] mp_tac) >> simp[]) >>
  `CL_Verify_denote (FST mpC) envC psi 0 cvTa0.type =
      SOME (CL_Semantics_mkPisAV (dR.ppsM 0 psi) (CL_Term_Term_sort (CL_Level_eval psi dR.resSort))) /\
   LENGTH (dR.ppsM 0 psi) = pp.nP + CL_Model_BlockData_nIdxAt dR 0` by
    (qpat_assum `CL_Model_FormerData _ _ _ _ _ _ _`
       (strip_assume_tac o ONCE_REWRITE_RULE [CL_Model_FormerData_def]) >> simp[]) >>
  qpat_assum `CL_openPisAtFvars pp.nP cvTa0.type 0 = SOME _`
    (mp_tac o MATCH_MP CL_Model_denote_openPis) >>
  disch_then (qspecl_then [`FST mpC`, `envC`, `psi`,
      `CL_Semantics_mkPisAV (dR.ppsM 0 psi) (CL_Term_Term_sort (CL_Level_eval psi dR.resSort))`] mp_tac) >>
  simp[] >> strip_tac >>
  `pps = CL_Model_BlockData_params dR psi` by
    (`pp.nP <= LENGTH (dR.ppsM 0 psi)` by simp[] >>
     qpat_assum `pp.nP <= LENGTH (dR.ppsM 0 psi)`
       (qspec_then `CL_Term_Term_sort (CL_Level_eval psi dR.resSort)` assume_tac o
        MATCH_MP CL_Model_stripPisAV_mkPisAV_take) >>
     fs[CL_Model_BlockData_params_def]) >>
  qabbrev_tac `pdoms = CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c` >>
  `LENGTH pdoms = CL_BlockShape_rulePrefixAt pp c` by
    (simp[Abbr`pdoms`] >>
     qspecl_then [`L`] mp_tac CL_Model_blockRulePdomsAV_length >> simp[] >>
     disch_then (qspecl_then [`envC`, `mpC`] mp_tac) >> simp[] >>
     disch_then (qspecl_then [`pp`, `CL_tgtRs out`, `FF`] mp_tac) >> simp[] >>
     disch_then (qspecl_then [`c`, `r`] mp_tac) >> simp[]) >>
  `LENGTH fvs = CL_BlockShape_majorIdxAt pp c + 1` by
    (qpat_assum `CL_openPisAtFvars (CL_BlockShape_majorIdxAt pp c + 1) _ _ = SOME (fvs,_)`
      (ACCEPT_TAC o MATCH_MP CL_Verify_openPisAtFvars_length)) >>
  (* The binder types agree after erasure, so their denotations agree. *)
  `TAKE pp.nP pdoms = pps` by
    (qpat_x_assum `pps = CL_Model_BlockData_params dR psi` (K ALL_TAC) >>
     irule LIST_EQ >> simp[LENGTH_TAKE] >>
     rpt strip_tac >> rename1 `i < pp.nP` >>
     `oEL i fvs = SOME (EL i fvs)` by (simp[oEL_EQ_EL] >> decide_tac) >>
     `oEL i fvsG = SOME (EL i fvs)` by
       (`oEL i (TAKE pp.nP fvs) = SOME (EL i fvs)` by simp[genParams_oEL_take] >>
        qpat_assum `TAKE pp.nP fvs = TAKE pp.nP fvsG` (fn eq =>
          qpat_assum `oEL i (TAKE pp.nP fvs) = SOME (EL i fvs)`
            (ACCEPT_TAC o MATCH_MP oEL_TAKE_E o ONCE_REWRITE_RULE [eq]))) >>
     `oEL i g.params = SOME (EL i g.params)` by simp[oEL_EQ_EL] >>
     `oEL i nds = SOME (CL_ClassGen_binder g (EL i g.params))` by
       (`i < LENGTH g.pre` by decide_tac >>
        drule_all CL_Model_ClassGen_pre_param >>
        simp[Abbr`nds`, oEL_EQ_EL, EL_APPEND1]) >>
     `CL_Expr_ErasedEq (CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD (EL i fvs)) (CL_ClassGen_binder g (EL i g.params))` by
       (qpat_assum `!i x nd. oEL i fvsG = SOME x ==> _` (qspecl_then [`i`, `EL i fvs`, `CL_ClassGen_binder g (EL i g.params)`] mp_tac) >> simp[]) >>
     `?pd. oEL i (CL_Model_blockRecRdsAV (FST mpC) envC pp (CL_tgtRs out) psi c) = SOME pd /\
        CL_Verify_denote (FST mpC) envC psi i (CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD (EL i fvs)) = SOME pd` by
       (qpat_assum `!j x. oEL j fvs = SOME x ==> _` (qspecl_then [`i`, `EL i fvs`] mp_tac) >> simp[]) >>
     `?p. oEL i pps = SOME p /\
        CL_Verify_denote (FST mpC) envC psi i (CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD (EL i g.params)) = SOME p` by
       (qpat_assum `g.params = (FST (SND (SND R))).params` (fn eq =>
          qpat_assum `!j x. oEL j (FST (SND (SND R))).params = SOME x ==> _`
            (mp_tac o ONCE_REWRITE_RULE [GSYM eq])) >>
        disch_then (qspecl_then [`i`, `EL i g.params`] mp_tac) >>
        impl_tac >- first_assum ACCEPT_TAC >>
        disch_then ACCEPT_TAC) >>
     `CL_Verify_denote (FST mpC) envC psi i (CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD (EL i fvs)) =
        CL_Verify_denote (FST mpC) envC psi i (CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD (EL i g.params))` by
       (qpat_assum `CL_Expr_ErasedEq (CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD (EL i fvs)) (CL_ClassGen_binder g (EL i g.params))`
          (qspecl_then [`FST mpC`, `envC`, `psi`, `i`] ACCEPT_TAC o
           MATCH_MP CL_Verify_denote_erasedEq o REWRITE_RULE [genParams_binder_fvarTypeD])) >>
     `oEL i pdoms = oEL i (CL_Model_blockRecRdsAV (FST mpC) envC pp (CL_tgtRs out) psi c)` by
       (simp[Abbr`pdoms`, CL_Model_blockRulePdomsAV_def, genParams_oEL_take] >> decide_tac) >>
     `oEL i pdoms = SOME pd` by
       (qpat_assum `oEL i pdoms = oEL i _` (fn th => ONCE_REWRITE_TAC [th]) >>
        first_assum ACCEPT_TAC) >>
     `EL i pdoms = pd` by
       (qpat_assum `oEL i pdoms = SOME pd`
         (ACCEPT_TAC o GSYM o CONJUNCT2 o REWRITE_RULE [oEL_EQ_EL])) >>
     `EL i pps = p` by
       (qpat_assum `oEL i pps = SOME p`
         (ACCEPT_TAC o GSYM o CONJUNCT2 o REWRITE_RULE [oEL_EQ_EL])) >>
     qpat_assum `EL i pps = p` (fn eq => ONCE_REWRITE_TAC [eq]) >>
     qpat_assum `CL_Verify_denote _ _ _ _ _ = SOME pd` (fn left =>
       qpat_assum `CL_Verify_denote _ _ _ _ _ = SOME p` (fn right =>
         qpat_assum `CL_Verify_denote _ _ _ _ _ = CL_Verify_denote _ _ _ _ _`
           (mp_tac o ONCE_REWRITE_RULE [left, right]))) >>
     simp[EL_TAKE]) >>
  `dR.nP <= LENGTH pdoms` by simp[] >>
  qspec_then `L` mp_tac CL_Model_spineFit_take >> simp[] >>
  disch_then (qspecl_then [`pdoms`, `rho`, `xs`] mp_tac) >> simp[] >>
  disch_then (qspec_then `pp.nP` mp_tac) >> simp[]
QED
