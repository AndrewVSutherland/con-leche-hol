Theory CL3_Model_Inductives_GenClassNodes_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Inductives_RecCheck
  CLT_SetTheory_Core CLT3_Kernel_Error CLT3_Kernel_Name CL_Model_CtxOkKit_1 CLT_Semantics_Interp
  CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit CLT_Rules_Rel CLT_Kernel_Level
  CLT_Semantics_Sat CLT_Model_Env_EnvModel CLT3_Kernel_ExprOps CLT_Verify_Level CLT_Model_Currency
  CLT_Verify_Shift CLT_Model_Rules_Motive CLT_Verify_Denote_Lemmas CLT_Verify_Denote CLT_SetTheory_Derive_TypeU
  CLT_Verify_InferLeaves CL3_Model_Inductives_DeclBlock_1 CL3_Model_Inductives_DeclBlock_2
  CL3_Model_Inductives_DeclBlock_3 CL3_Model_Inductives_DeclBlock_4 CL3_Model_Inductives_DeclBlock_5
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3 CL3_Model_Inductives_BlockStageCtors_4 CL3_Model_Cover_1
  CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Inductives_BlockDatum_1
  CL3_Model_Inductives_BlockDatum_2 CL3_Model_Inductives_BlockDatum_3 CL3_Model_Inductives_BlockDatum_4
  CL3_Model_Inductives_BlockDatum_5 CL3_Model_Inductives_BlockAssembly_1 CL3_Model_Inductives_BlockAssembly_2
  CL3_Model_Inductives_BlockAssembly_3 CL3_Model_Inductives_BlockAssembly_4
  CL3_Model_Inductives_BlockAssembly_5 CL3_Model_Inductives_BlockAssembly_6
  CL3_Model_Inductives_BlockAssembly_7 CL3_Model_Inductives_BlockAssembly_8
  CL3_Model_Inductives_BlockAssembly_9 CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2
  CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5
  CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8
  CL3_Model_Inductives_GenRecAssembly_1 CL3_Model_Inductives_GenRecAssembly_2 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_Inductives_PositivityInv_1
  CL3_Verify_Inductives_PositivityInv_2 CL3_Verify_Inductives_PositivityInv_3 CL3_Verify_Inductives_PosNodes_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Model_CtxOkP_1 CL3_Model_Inductives_FamilyRun_1 CL3_Model_Inductives_FamilyRun_2
  CL3_Model_Inductives_ContSem_1 CL3_Model_Inductives_ContSem_2 CL3_Model_Inductives_ContSem_3
  CL3_Model_Inductives_ContSem_4 CL3_Model_Inductives_ContSem_5 CL3_Model_Inductives_ContWalk_1
  CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3 CL3_Model_Inductives_ContWalk_4
  CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6 CL3_Model_Inductives_ContWalk_7
  CL3_Model_Inductives_ContWalk_8 CL3_Model_Inductives_ContWalk_9 CL3_Model_Inductives_ContWalk_10
  CL3_Model_Inductives_ContWalk_11 CL3_Model_Inductives_ContWalk_12 CL3_Model_Inductives_ContWalk_13
  CL3_Model_Inductives_ContWalk_14 CL3_Model_Inductives_TargetNodeAdm_1 CL3_Model_Inductives_TargetNodeAdm_2
  CL3_Model_Inductives_TargetNodeAdm_3 CL3_Model_Inductives_TargetNodeAdm_4
  CL3_Model_Inductives_TargetNodeDynOf_1 CL3_Model_Inductives_TargetNodeDynOf_2
  CL3_Model_Inductives_TargetNodeDynOf_3 CL3_Model_Inductives_TargetNodeDynOf_4
  CL3_Model_Inductives_TargetNodeDynOf_5 CL3_Model_Inductives_TargetNodeDynOf_6
  CL3_Model_Inductives_TargetNodeDynOf_7 CL3_Model_Inductives_TargetNodeDynOf_8
  CL3_Model_Inductives_TargetNodeDynOf_9 CL3_Model_Inductives_TargetNodeDynOf_10
  CL3_Model_Inductives_TargetNodeDynOf_11 CL3_Model_Inductives_TargetNodeDynOf_12
  CL3_Model_Inductives_TargetNodeDynOf_13 CL3_Model_Inductives_TargetNodeTie_1
  CL3_Model_Inductives_TargetNodeTie_2 CL3_Model_Capstone_1 CL3_Model_Inductives_TargetNodeCalls_1
  CL3_Model_Inductives_TargetNodeCalls_2 CL3_Model_Inductives_TargetNodeCalls_3 CL3_Model_Env_Laws_1
  CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3
  CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6
  CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9
  CL3_Model_Inductives_ContN2_10 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Model_Inductives_PosDerivNodes_1 CL3_Model_Inductives_PosDerivNodes_2
  CL3_Model_Inductives_PosDerivNodes_3 CL3_Model_Inductives_PosDerivNodes_4
  CL3_Model_Inductives_PosDerivNodes_5 CL3_Model_Inductives_ContLeaf_1 CL3_Model_Inductives_ContLeaf_2
  CL3_Model_Inductives_ContLeaf_3 CL3_Model_Inductives_ContLeaf_4 CL3_Model_Inductives_ContLeaf_5
  CL3_Model_Inductives_ContLeaf_6 CL3_Kernel_Inductives_Positivity_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Model_Inductives_TargetNodeList_1 CL3_Model_Inductives_TargetNodeList_2
  CL3_Model_Inductives_TargetNodeList_3 CL3_Model_Inductives_TargetNodeList_4
  CL3_Model_Inductives_TargetNodeList_5 CL3_Model_Inductives_TargetNodeList_6
  CL3_Model_Inductives_TargetNodeList_7 CL3_Model_Inductives_TargetNodeList_8
  CL3_Model_Inductives_TargetNodeList_9 CL3_Model_Inductives_TargetNodeList_10
  CL3_Model_Inductives_TargetClass_1 CL3_Model_Inductives_TargetClass_2 CL3_Model_Inductives_BlockAbsRead_1
  CL3_Model_Inductives_ContLeaf_5 CL3_Model_Inductives_PosDerivNodes_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.GenRecCtx.base  Model_Inductives_GenClassNodes.lean:43 *)
Theorem CL_Model_GenRecCtx_base:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (block:CL_ConstantInfo list) (envC:CL_Env) (envI:CL_Env) (pp:CL_BlockShape)
      (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
      (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
      (dR:'V CL_Model_BlockData) (isRecR:bool)
      (A:num -> (CL_Name -> num) -> CL_Term_Term)
      (kindsR:CL_NestFieldKind list list list) (nfsR:CL_Expr list list) (posR:CL_NestState).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_Model_GenRecCtx L FF block envC envI pp out mpC dR isRecR A kindsR nfsR posR ==>
       CL_Model_RecCtxBase L FF envC envI pp mpC dR isRecR A kindsR nfsR posR)
Proof
  rw [CL_Model_GenRecCtx_def, CL_Model_RecCtxBase_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.dyn_nodeRunFit  Model_Inductives_GenClassNodes.lean:56 *)
Theorem CL_Model_dyn_nodeRunFit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (envI:CL_Env) (envC:CL_Env) (mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envI (FST mk) /\ CL_Model_EnvModelM L envI (FST mk) (SND mk) ==>
       (!(mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
          (!(ctx:CL_NestCtx) (d:'V CL_Model_BlockData) (ns:CL_PosTree list).
             CL_Model_DynCtx L FF envI envC mk mpC ctx d ns ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list).
                CL_Semantics_SpineFit L rho (CL_Model_BlockData_params d psi) (TAKE d.nP xs) ==>
                d.nP <= LENGTH xs ==>
                (!(t:CL_PosTree).
                   MEM t ns ==>
                   (!(n:CL_Name).
                      MEM n (MAP (\(x:CL_Name # CL_Expr). FST x) (CL_PosTree_grp t)) ==>
                      (!(cv:CL_ConstantVal) (caps:CL_IndCaps) (ty:CL_Expr).
                         CL_Env_findQ envI n = SOME (CL_ConstantInfo_indInfo cv caps) ==>
                         CL_familyTelescope_CheckM (CL_fueledOps CL_CheckMode_verified FF) envI cv caps =
                           CL_Except_ok ty ==>
                         (!(ab:CL_Term_Term list) (u:num).
                            CL_Verify_denote (FST mpC) envC (CL_Model_nodepsi envC psi t) 0 ty =
                              SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) ==>
                            CL_Semantics_SpineFit L rho (TAKE (LENGTH (CL_PosTree_key t).ds) ab)
                              (CL_Semantics_frameIdx (LENGTH (CL_PosTree_key t).ds)
                                 (CL_Model_nodeFr L (FST mpC) envC ctx psi rho xs t))))))))))
Proof
  rpt strip_tac >>
  qpat_x_assum `MEM n (MAP _ _)` mp_tac >> simp [MEM_MAP] >>
  disch_then (qx_choose_then `p` strip_assume_tac) >>
  `CL_Env_findQ envI (FST p) = SOME (CL_ConstantInfo_indInfo cv caps)` by metis_tac [] >>
  rename1 `CL_Model_DynCtx L FF envI envC mk mpC ctx d ns` >>
  qabbrev_tac `key = CL_PosTree_key t` >>
  qabbrev_tac `anc = CL_PosTree_anc t` >>
  qabbrev_tac `hi = CL_NestCtx_hiAt ctx (LENGTH anc)` >>
  qabbrev_tac `D = CL_Model_lfpSel L envC mpC (CL_Model_BlockData_toLfp d) key.cname` >>
  qabbrev_tac `Delta0 = REVERSE (CL_Model_BlockData_holeCtx d psi)` >>
  qabbrev_tac `Deltaa = CL_Model_stackCtx L envI (FST mk) psi ctx anc Delta0` >>
  qabbrev_tac `rhoT = CL_Model_trueVal L envC mpC ctx psi rho xs anc` >>
  qabbrev_tac `dsa = CL_Model_nodeDsaI L envI mk ctx psi t` >>
  qabbrev_tac `phi = CL_Level_substFn psi (cv:CL_ConstantVal).levelParams key.lvls` >>
  `CL_PosNodeOk (CL_fueledOps CL_CheckMode_verified FF) envI ctx t /\
   ctx.findQ (FST p) = CL_Env_findQ envI (FST p) /\
   CL_Model_NodeSemAt L envI (FST mk) psi ctx Delta0 t /\
   LENGTH Delta0 = CL_NestCtx_hiAt ctx 0 /\ ctx.nP = d.nP` by
    (qpat_x_assum `CL_Model_DynCtx _ _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Model_DynCtx_def, CL_Model_ContCover_def]) >>
     simp [Abbr `Delta0`]) >>
  `CL_familyKeyCheck_CheckM (CL_fueledOps CL_CheckMode_verified FF) envI ctx.findQ hi
     (FST p) key.lvls key.ds = CL_Except_ok ()` by
    (qpat_x_assum `CL_PosNodeOk _ _ _ _`
       (assume_tac o CONJUNCT1 o REWRITE_RULE [CL_PosNodeOk_def]) >>
     simp [Abbr `hi`, Abbr `anc`, Abbr `key`] >>
     drule CL_Model_posD_frame_ktys >> simp []) >>
  `CL_Rules_CertsF envI hi (CL_Expr_instantiateLevelParams cv.levelParams key.lvls ty) key.ds` by
    (qspecl_then [`envI`,`ctx.findQ`,`FF`,`hi`,`FST p`,`cv`,`caps`] mp_tac CL_Model_familyKeyCheck_inv >>
     simp [] >> disch_then (qspecl_then [`key.lvls`,`key.ds`] mp_tac) >>
     simp [] >> metis_tac [CL_Model_checkSpineAt_certs]) >>
  `MEM D (SND mk) /\
   (?lps. CL_Model_lpsOf envC key.cname = lps /\
          (!m. m < D.k ==> ?v c. CL_Env_findQ envI (CL_Model_LfpDatum_member D m) =
            SOME (CL_ConstantInfo_indInfo v c) /\ v.levelParams = lps) /\
          (!ph. LENGTH (D.params ph) = LENGTH key.ds)) /\
   CL_Model_GrpWf envI ctx D hi key.lvls key.ds (CL_PosTree_grp t)` by
    (mp_tac (Q.SPECL [`L`] CL_Model_dyn_nodeBlock) >>
     simp [] >> disch_then (qspecl_then [`FF`,`envI`,`envC`,`mk`] mp_tac) >>
     simp [] >> disch_then (qspec_then `mpC` mp_tac) >>
     simp [] >> disch_then (qspecl_then [`ctx`,`d`,`ns`] mp_tac) >>
     simp [] >> disch_then (qspec_then `t` mp_tac) >>
     simp [Abbr `D`, Abbr `hi`, Abbr `anc`, Abbr `key`] >>
     rpt strip_tac >> metis_tac []) >>
  `?mm. mm < D.k /\ FST p = CL_Model_LfpDatum_member D mm` by
    (qpat_x_assum `CL_Model_GrpWf _ _ _ _ _ _ _` mp_tac >>
     simp [CL_Model_GrpWf_def] >> metis_tac []) >>
  `CL_Model_nodepsi envC psi t = phi` by
    (sg `cv.levelParams = lps` >- metis_tac [CL_ConstantInfo_11, SOME_11] >>
     fs [CL_Model_nodepsi_def, Abbr `phi`, Abbr `key`]) >>
  `CL_Model_FormerRead L envI mk D mm ty` by
    (mp_tac (Q.SPEC `L` CL_Model_familyRead) >> simp [] >>
     disch_then (qspecl_then [`envI`,`mk`] mp_tac) >> simp [] >>
     disch_then (qspec_then `D` mp_tac) >> simp [] >>
     disch_then (qspec_then `mm` mp_tac) >> simp [] >>
     disch_then (qspecl_then [`cv`,`caps`] mp_tac) >> simp [] >>
     impl_tac >- metis_tac [] >>
     disch_then (qspecl_then [`FF`,`ty`] mp_tac) >> simp []) >>
  `~CL_Expr_hasFvar ty /\ CL_Expr_looseBVarsBounded 0 ty /\
   CL_Verify_denote (FST mk) envI phi 0 ty = SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) /\
   (!rr. CL_Semantics_WellDenoted L rr (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u))) /\
   LENGTH ab = LENGTH (D.pars mm phi ++ D.ids mm phi)` by
    (qpat_x_assum `CL_Model_FormerRead _ _ _ _ _ _` mp_tac >>
     simp [CL_Model_FormerRead_def] >> strip_tac >>
     qpat_x_assum `!ps. ?a v. _` (qspec_then `phi` (qx_choose_then `ab1` (qx_choose_then `u1` strip_assume_tac))) >>
     `!dd ea. CL_Verify_denote (FST mk) envI phi dd ty = SOME ea ==>
              CL_Verify_denote (FST mpC) envC phi dd ty = SOME ea` by
       (qpat_x_assum `CL_Model_DynCtx _ _ _ _ _ _ _ _ _` mp_tac >>
        simp [CL_Model_DynCtx_def] >> metis_tac []) >>
     `ab = ab1 /\ u = u1` by metis_tac [CL_Model_mkPisAV_sort_inj, SOME_11] >>
     fs [CL_Model_WellDenotedTy_def]) >>
  `LENGTH (D.pars mm phi) = LENGTH (D.params phi)` by
    (`CL_Model_LfpClause L (FST mk) D` by metis_tac [CL_Model_EnvModelM_lfpClause_of_mem] >>
     qpat_x_assum `CL_Model_LfpClause _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Model_LfpClause_def]) >> simp []) >>
  `LENGTH key.ds <= LENGTH ab` by fs [LENGTH_APPEND] >>
  `LENGTH Deltaa = hi` by
    (simp [Abbr `Deltaa`, Abbr `hi`] >> metis_tac [CL_Model_stackCtx_length_hi]) >>
  `CL_Semantics_Sat L Deltaa rhoT` by
    (simp [Abbr `Deltaa`, Abbr `Delta0`, Abbr `rhoT`, Abbr `anc`] >>
     metis_tac [CL_Model_dyn_trueVal_sat, LESS_EQ_REFL]) >>
  `CL_Verify_DenoteSpine (FST mk) envI psi hi key.ds dsa` by
    (simp [Abbr `hi`, Abbr `anc`, Abbr `key`, Abbr `dsa`] >> metis_tac [CL_Model_dyn_dsaI]) >>
  `!x. MEM x key.ds ==> CL_Model_CtxOk L envI (FST mk) psi hi Deltaa x` by
    (qpat_x_assum `CL_Model_NodeSemAt _ _ _ _ _ _ _` mp_tac >>
     simp [CL_Model_NodeSemAt_def, Abbr `Deltaa`, Abbr `hi`, Abbr `anc`, Abbr `key`] >>
     metis_tac [CL_Model_CtxOkP_toCtxOk]) >>
  `!x. MEM x key.ds ==> CL_Model_Rules_Frame hi x /\ CL_Model_CtxOkS L envI (FST mk) psi hi Deltaa x` by
    (rpt strip_tac >-
      (qpat_x_assum `CL_Model_NodeSemAt _ _ _ _ _ _ _` mp_tac >>
       simp [CL_Model_NodeSemAt_def, CL_Model_Rules_Frame_def, Abbr `hi`, Abbr `anc`, Abbr `key`] >>
       metis_tac [CL_Model_posNodeOk_dsAnc]) >>
     metis_tac [CL_Model_CtxOk_toS]) >>
  `!x. MEM x key.ds ==> CL_Model_LeavesGr L envI (FST mk) psi hi x rhoT` by
    metis_tac [CL_Model_CtxOk_leavesGr] >>
  `CL_Model_Rules_RulesInputs L envI (FST mk) psi` by metis_tac [CL_Model_Rules_RulesInputs_ofSem] >>
  `CL_Semantics_SpineFit L (\j. rhoT (j + hi)) (TAKE (LENGTH key.ds) ab)
     (MAP (CL_Semantics_interp L rhoT) dsa)` by
    (mp_tac (Q.SPECL [`L`] CL_Model_keyRunFit) >>
     simp [] >> disch_then (qspecl_then [`envI`,`psi`,`mk`] mp_tac) >>
     simp [] >> disch_then (qspec_then `ty` mp_tac) >>
     simp [] >> disch_then (qspecl_then [`cv.levelParams`,`key.lvls`,`hi`,`key.ds`] mp_tac) >>
     simp [] >> disch_then (qspecl_then [`ab`,`u`] mp_tac) >>
     qpat_x_assum `Abbrev (phi = _)` (fn h =>
       simp [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] h)]) >>
     disch_then (qspecl_then [`Deltaa`] mp_tac) >> simp [] >>
     disch_then (qspecl_then [`dsa`] mp_tac) >> simp [] >>
     disch_then (qspecl_then [`rhoT`] mp_tac) >> simp []) >>
  `(\j. rhoT (j + hi)) = rho` by
    (simp [FUN_EQ_THM, Abbr `rhoT`, Abbr `hi`] >> irule CL_Model_trueVal_tail >> simp []) >>
  `CL_Model_nodeFr L (FST mpC) envC ctx psi rho xs t = CL_Model_keyFrame L dsa hi rhoT` by
    (qpat_assum `MEM t ns` (mp_tac o REWRITE_RULE [MEM_EL]) >>
     disch_then (qx_choose_then `i` strip_assume_tac) >>
     `CL_List_getD ns i CL_instInhabitedPosTree = t` by
       simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM] >>
     mp_tac (Q.SPECL [`L`] CL_Model_dyn_nlFr) >>
     simp [] >> disch_then (qspecl_then [`FF`,`envI`,`envC`,`mk`] mp_tac) >>
     simp [] >> disch_then (qspec_then `mpC` mp_tac) >>
     simp [] >> disch_then (qspecl_then [`ctx`,`d`,`ns`] mp_tac) >>
     simp [] >> disch_then (qspec_then `SUC i` mp_tac) >>
     simp [EL_MEM] >> disch_then (qspecl_then [`psi`,`rho`,`xs`] mp_tac) >>
     simp [CL_Model_nlFr_def, Abbr `dsa`, Abbr `hi`, Abbr `rhoT`, Abbr `anc`]) >>
  `LENGTH dsa = LENGTH key.ds` by simp [CL_Model_nodeDsaI_def, Abbr `dsa`, Abbr `key`] >>
  `CL_Semantics_frameIdx (LENGTH key.ds) (CL_Model_keyFrame L dsa hi rhoT) =
    MAP (CL_Semantics_interp L rhoT) dsa` by
    metis_tac [CL_Model_keyFrame_def, CL_Semantics_frameIdx_consList', LENGTH_MAP] >>
  fs [Abbr `key`]
QED
