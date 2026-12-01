Theory CL3_Model_Inductives_BlockPosRun_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CheckerBase CLT3_Kernel_Env
  CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_Tower_TowerKit
  CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_EnvWF CLT_Verify_InferLeaves CLT_Verify_Shift CLT_Model_Rules_Inputs CLT_Model_Rules_Motive
  CLT_SetTheory_Derive_Graphs CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CL_Verify_Shift_1 CL_Verify_Denote_IndFrame_1 CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_CtxOkP_1 CL3_Model_Inductives_BlockAbsRead_1
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_BlockStageCtors_1
  CL3_Model_Inductives_BlockStageCtors_2 CL3_Model_Inductives_BlockStageCtors_3
  CL3_Model_Inductives_BlockStageCtors_4 CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Verify_Inductives_PosDerivFun_1 CL3_Verify_Inductives_PosDerivFun_2 CL3_Verify_Inductives_PosDerivFun_3
  CL3_Verify_Inductives_PosDerivInv_1 CL3_Verify_Inductives_PosDerivInv_2 CL3_Verify_Inductives_PosDerivInv_3
  CL3_Verify_Inductives_PosDerivInv_4 CL3_Verify_Inductives_PosDerivInv_5 CL3_Verify_Inductives_PosDerivInv_6
  CL3_Verify_Inductives_PosDerivInv_7 CL3_Verify_Inductives_PosDerivInv_8 CL3_Verify_Inductives_PositivityInv_1
  CL3_Verify_Inductives_PositivityInv_2 CL3_Verify_Inductives_PositivityInv_3 CL3_Kernel_TypeChecker_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
  CL3_Verify_Inductives_NestNfScope_1 CL3_Verify_Inductives_NestNfScope_2 CL3_Verify_Inductives_NestNfScope_3
  CL3_Verify_Inductives_NestNfScope_4 CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2
  CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4
  CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8
  CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12
  CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16
  CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Kernel_Inductives_SumInstall_1 CL3_Model_Inductives_BlockPosRun_1 CL3_Model_Inductives_BlockPosRun_2
  CL3_Model_Inductives_BlockPosRun_3 CL3_Model_Inductives_BlockPosRun_4 CL3_Model_Inductives_BlockPosRun_5
  CL3_Model_Inductives_BlockPosRun_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem blockPosRun_head_mem:
  !xs x. CL_List_headQ xs = SOME x ==> MEM x xs
Proof
  Cases >> simp [CL_List_headQ_def]
QED

Theorem blockPosRun_param_WScoped:
  !p ty fvsP rest findQ x.
    CL_openPisAtFvars p.nP ty 0 = SOME (fvsP, rest) ==>
    ~CL_Expr_hasFvar ty ==> MEM x fvsP ==>
    CL_Expr_WScoped (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP findQ) 0) x
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >>
  `CL_Expr_WScoped 0 ty` by metis_tac [CL_Expr_WScoped_of_not_hasFvar] >>
  `CL_Expr_WScoped p.nP x` by metis_tac [CL_openPisAtFvars_WScoped, ADD_CLAUSES] >>
  `?i. i < LENGTH fvsP /\ EL i fvsP = x` by metis_tac [MEM_EL] >>
  `oEL i fvsP = SOME x` by simp [oEL_THM] >>
  `?dom. x = CL_Expr_fvar i dom` by metis_tac [CL_openPisAtFvars_index, ADD_CLAUSES] >>
  gvs [CL_NestCtx_hiAt_def, CL_BlockShape_nestCtx_def, CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Model.checkBlockPositivity_derivM  Model_Inductives_BlockPosRun.lean:699 *)
Theorem CL_Model_checkBlockPositivity_derivM:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(FF:num) (p:CL_BlockShape) (kinds:CL_NestFieldKind list list list) (nfs:CL_Expr list list) (pos:CL_NestState).
       CL_PositivityRun (CL_fueledOps CL_CheckMode_verified FF) env (CL_Env_findQ env) p kinds nfs pos ==>
       MAP (\(x:CL_MemberShape). x.cvT) p.members = CL_BlockShape_formers p ==>
       (!(cv:CL_ConstantVal). MEM cv (CL_BlockShape_formers p) ==> ~CL_Expr_hasFvar cv.type) ==>
       (!(c:num) (cs:(CL_ConstantVal # num) list).
          oEL c (CL_BlockShape_memberCtors p) = SOME cs ==>
          (!(j:num) (ctor:CL_ConstantVal # num). oEL j cs = SOME ctor ==> ~CL_Expr_hasFvar (FST ctor).type)) ==>
       (!(c:num) (cs:(CL_ConstantVal # num) list).
          oEL c (CL_BlockShape_memberCtors p) = SOME cs ==>
          (!(ctor:CL_ConstantVal # num). MEM ctor cs ==> (FST ctor).levelParams = CL_BlockShape_lps p)) ==>
       (?(cvTa0:CL_ConstantVal) (fvsP:CL_Expr list) (rest:CL_Expr) (holes:CL_Expr list).
          CL_List_headQ (CL_BlockShape_formers p) = SOME cvTa0 /\
          CL_openPisAtFvars p.nP cvTa0.type 0 = SOME (fvsP, rest) /\
          CL_nestHoles (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) = SOME holes /\
          (!(c:num) (cs:(CL_ConstantVal # num) list).
             oEL c (CL_BlockShape_memberCtors p) = SOME cs ==>
             (!(j:num) (ctor:CL_ConstantVal # num).
                oEL j cs = SOME ctor ==>
                (?(crest:CL_Expr) (ks:CL_NestFieldKind list) (ts:CL_PosTree list).
                   CL_nestCrest (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)).names
                     (MAP CL_Level_param (CL_BlockShape_lps p))
                     fvsP
                     holes
                     (FST ctor).type =
                     SOME crest /\
                   CL_MemberCtorD (CL_fueledOps CL_CheckMode_verified FF) env
                     (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env))
                     (SND ctor)
                     crest
                     ks
                     (CL_List_getD (CL_List_getD nfs c []) j CL_instInhabitedExpr)
                     ts /\
                   CL_List_getD (CL_List_getD kinds c []) j [] = ks /\
                   (?(ty:CL_Expr) (u:CL_Level).
                      (CL_fueledOps CL_CheckMode_verified FF).inferType env
                        (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0)
                        crest =
                        CL_Except_ok ty /\
                      (CL_fueledOps CL_CheckMode_verified FF).ensureSort env
                        (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0)
                        ty =
                        CL_Except_ok u) /\
                   CL_Expr_allLevelParamsDefined (CL_BlockShape_lps p)
                     (CL_List_getD (CL_List_getD nfs c []) j CL_instInhabitedExpr) /\
                   (?(xq:CL_Expr list # CL_Expr) (sorts:CL_Level list).
                      CL_openPisAtFvars (SND ctor)
                        (CL_List_getD (CL_List_getD nfs c []) j CL_instInhabitedExpr)
                        (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0) =
                        SOME xq /\
                      CL_FieldSorts CL_CheckMode_verified FF env
                        (CL_Level_isEquiv p.resSort CL_Level_zero = SOME T)
                        F
                        p.resSort
                        (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0)
                        (FST xq)
                        []
                        (SND ctor)
                        sorts) /\
                   (?(A:CL_Expr).
                      CL_nestCanonCrest (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)).names
                        (MAP CL_Level_param (CL_BlockShape_lps p))
                        p.nP
                        (FST ctor).type =
                        SOME A /\
                      ~CL_Expr_nestOcc (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)).names 0 0 A) /\
                   CL_TreeRec (CL_fueledOps CL_CheckMode_verified FF) env
                     (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env))
                     pos.ctorNfs
                     ts))) /\
          CL_CtorsRecRoot (CL_fueledOps CL_CheckMode_verified FF) env
            (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env))
            holes
            pos.ctorNfs
            (CL_BlockShape_memberCtors p)))
Proof
  rpt strip_tac >>
  `!dep e w. (CL_fueledOps CL_CheckMode_verified FF).whnf env dep e = CL_Except_ok w ==>
     CL_Expr_WScoped dep e ==> CL_Expr_WScoped dep w` by
    (simp [CL_fueledOps_def] >> metis_tac [CL_whnf_WScoped]) >>
  drule_all_then strip_assume_tac CL_checkBlockPositivity_deriv >>
  `CL_NestCtxOk (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env))` by
    (drule_then (qspecl_then [`p`, `fvsP`] mp_tac) CL_nestCtx_ok_of_envWF >>
     impl_tac >-
       (gen_tac >> disch_tac >> qpat_x_assum `!cv. MEM cv _ ==> ~CL_Expr_hasFvar _` irule >>
        qpat_x_assum `MAP _ _ = _` (SUBST1_TAC o SYM) >>
        simp [MEM_MAP] >> metis_tac []) >> simp []) >>
  `!x. MEM x fvsP ==> CL_Expr_WScoped
     (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0) x` by
    (rpt strip_tac >>
     irule (Q.SPECL [`p`, `(cvTa0:CL_ConstantVal).type`, `fvsP`, `rest`,
                     `CL_Env_findQ env`, `x`] blockPosRun_param_WScoped) >>
     simp [] >> metis_tac [blockPosRun_head_mem]) >>
  qpat_x_assum `CL_NestCtxOk _ ==> _` (drule_all_then strip_assume_tac) >>
  drule_all_then strip_assume_tac CL_checkBlockPositivity_inv_gen >>
  gvs [] >> rpt strip_tac >>
  first_x_assum (fn th =>
    if can (find_term (same_const ``CL_MemberCtorD``)) (concl th)
    then qspecl_then [`c`, `cs`] mp_tac th else NO_TAC) >> simp [] >>
  disch_then (qspecl_then [`j`, `ctor`] strip_assume_tac) >> gvs [] >>
  first_x_assum (fn th =>
    if can (find_term (same_const ``CL_checkStructFieldSortsI_CheckM``)) (concl th)
    then qspecl_then [`c`, `cs`] mp_tac th else NO_TAC) >> simp [] >>
  disch_then (qspecl_then [`j`, `ctor`] strip_assume_tac) >> gvs [] >>
  drule_then strip_assume_tac CL_checkStructFieldSortsI_inv >>
  qexists_tac `ts` >> simp [] >> qexists_tac `sorts` >> simp []
QED
