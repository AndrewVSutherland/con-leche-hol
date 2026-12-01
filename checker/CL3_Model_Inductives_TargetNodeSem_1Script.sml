Theory CL3_Model_Inductives_TargetNodeSem_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Model_Rules_Inputs CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity
  CL_Verify_Denote_IndFrame_1 CLT3_Kernel_Env CLT_Model_Rules_Motive CLT_Kernel_ExprOps
  CL_Verify_Denote_ErasedEq_1 CLT_Semantics_Tower_TowerKit CLT3_Kernel_Inductives_BlockInstall
  CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Env_EnvModel CL_Verify_Subst_1 CLT_Verify_Denote
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_BlockAbsRead_1 CL3_Model_Inductives_FormerInEnv_1
  CL3_Model_Inductives_FormerInEnv_2 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_CtxOkP_1 CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2
  CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_BlockStageCtors_1
  CL3_Model_Inductives_BlockStageCtors_2 CL3_Model_Inductives_BlockStageCtors_3
  CL3_Model_Inductives_BlockStageCtors_4 CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Kernel_TypeChecker_1
  CL3_Model_Inductives_BlockPosRun_1 CL3_Model_Inductives_BlockPosRun_2 CL3_Model_Inductives_BlockPosRun_3
  CL3_Model_Inductives_BlockPosRun_4 CL3_Model_Inductives_BlockPosRun_5 CL3_Model_Inductives_BlockPosRun_6
  CL3_Model_Inductives_BlockPosRun_7 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Kernel_CheckerBase_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockCtorCrest  Model_Inductives_TargetNodeSem.lean:44 *)
Theorem CL_Model_blockCtorCrest:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num).
          CL_Model_Rules_RulesInputs L env m psi ==>
          (!(FF:num) (d:'V CL_Model_BlockData) (lps:CL_Name list) (formers:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool).
             CL_Model_BlockNamesOk d formers ==>
             CL_Model_BlockHoleCtxFacts L env m d lps formers p1 isRec ==>
             (!(p:CL_BlockShape).
                CL_BlockShape_memberNames p = d.memberNames ==>
                MAP (\(x:CL_MemberShape). x.cvT) p.members = formers ==>
                CL_BlockShape_lps p = lps ==>
                p.nP = d.nP ==>
                d.k = LENGTH d.memberNames ==>
                (!(cvTa0:CL_ConstantVal) (fvsP:CL_Expr list) (rest:CL_Expr) (holes:CL_Expr list).
                   CL_List_headQ formers = SOME cvTa0 ==>
                   CL_openPisAtFvars p.nP cvTa0.type 0 = SOME (fvsP, rest) ==>
                   CL_nestHoles (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) = SOME holes ==>
                   (!(c:num) (j:num) (ctor:CL_ConstantVal # num).
                      oEL j (d.ctorsM c) = SOME ctor ==>
                      ~CL_Expr_hasFvar (FST ctor).type ==>
                      CL_Expr_looseBVarsBounded 0 (FST ctor).type ==>
                      (!(crest:CL_Expr).
                         CL_nestCrest (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)).names
                           (MAP CL_Level_param (CL_BlockShape_lps p))
                           fvsP
                           holes
                           (FST ctor).type =
                           SOME crest ==>
                         (!(ty:CL_Expr).
                            CL_inferTypeCore CL_CheckMode_verified F env FF
                              (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0)
                              crest =
                              CL_Except_ok ty ==>
                            (!(u:CL_Level).
                               CL_ensureSortCore CL_CheckMode_verified F env FF
                                 (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0)
                                 ty =
                                 CL_Except_ok u ==>
                               (!(tyN:CL_Expr) (ksD:CL_NestFieldKind list) (ts:CL_PosTree list).
                                  CL_MemberCtorD (CL_fueledOps CL_CheckMode_verified FF) env
                                    (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env))
                                    (SND ctor)
                                    crest
                                    ksD
                                    tyN
                                    ts ==>
                                  (?(ca:CL_Term_Term).
                                     CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0 =
                                       d.nP + d.k /\
                                     CL_Model_Rules_Frame (d.nP + d.k) crest /\
                                     CL_Model_CtxOkP L env m psi (d.nP + d.k)
                                       (REVERSE (CL_Model_BlockData_holeCtx d psi))
                                       crest /\
                                     CL_Verify_denote m env psi (d.nP + d.k) crest = SOME ca /\
                                     CL_Model_Rules_GradedTy L (REVERSE (CL_Model_BlockData_holeCtx d psi))
                                       ca)))))))))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_BlockHoleCtxFacts _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_BlockHoleCtxFacts_def]) >>
  qpat_assum `!c j ctor. _ ==> CL_Model_BlockCtorRead _ _ _ _ _ _ _ _ /\ _`
    (qspecl_then [`c`, `j`, `ctor`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >>
  qpat_x_assum `CL_Model_BlockAbsRead _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_BlockAbsRead_def]) >>
  qspecl_then [`CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)`,
    `holes`, `(FST ctor).type`, `crest`] mp_tac CL_Model_canonCrest_of_walk >>
  impl_tac >- (simp [CL_BlockShape_nestCtx_def] >>
     drule CL_openPisAtFvars_index >> simp []) >>
  impl_tac >- (simp [CL_BlockShape_nestCtx_def] >>
     drule CL_Verify_openPisAtFvars_length >> simp []) >>
  impl_tac >- (rpt strip_tac >>
     `t < LENGTH holes` by fs [oEL_EQ_EL] >>
     drule CL_nestHoles_length >> strip_tac >>
     drule CL_nestHoles_getElemQ >> disch_then (qspec_then `t` mp_tac) >>
     impl_tac >- fs [] >>
     qpat_assum `oEL t holes = SOME x` (fn h => simp [h, SOME_11]) >>
     strip_tac >> simp []) >>
  impl_tac >- (qpat_assum `CL_nestCrest _ _ _ _ _ = SOME crest`
       (mp_tac o SIMP_RULE (srw_ss()) [CL_BlockShape_nestCtx_def]) >>
     simp [CL_BlockShape_nestCtx_def]) >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) [CL_BlockShape_nestCtx_def]) >>
  `CL_Expr_ErasedEq crest A` by (qpat_x_assum `CL_nestCanonCrest (CL_BlockShape_memberNames p) _ _ _ = SOME _`
       mp_tac >> simp [] >> strip_tac >> gvs []) >>
  qpat_assum `!psi. ?abD abN. _` (qspec_then `psi` strip_assume_tac) >>
  qspecl_then [`m`, `env`, `psi`, `crest`, `A`] mp_tac CL_Verify_denote_erasedEq >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `d.nP + d.k` assume_tac) >>
  `?ca. CL_Verify_denote m env psi (d.nP + d.k) crest = SOME ca`
    by (qpat_assum `CL_Verify_denote _ _ _ _ crest = CL_Verify_denote _ _ _ _ A`
        SUBST1_TAC >>
       qpat_x_assum `CL_Verify_denote _ _ _ _ A = SOME _` mp_tac >> simp []) >>
  let
    fun step xs = disch_then (mp_tac o Q.SPECL xs)
    val solve = impl_tac >- (first_assum ACCEPT_TAC ORELSE
      (rpt strip_tac >> qpat_assum `!t. _ ==> !psi rho. _`
        (qspecl_then [`t`] mp_tac) >> simp [] >>
       disch_then (qspecl_then [`psi`, `rho`] mp_tac) >> simp []))
  in
    qspec_then `L` mp_tac CL_Model_blockWalkCtx >> solve >>
    step [`env`, `m`] >> solve >> step [`psi`] >> solve >>
    step [`FF`, `d`, `formers`, `p1`, `isRec`] >> solve >> solve >> solve >>
    step [`p`] >> solve >> solve >> solve >> solve >>
    step [`cvTa0`, `fvsP`, `rest`, `holes`] >> solve >> solve >> solve >>
    step [`ctor`] >> solve >> solve >> step [`crest`] >> solve >>
    step [`ty`] >> solve >> step [`u`] >> solve >>
    step [`tyN`, `ksD`, `ts`] >> solve >> step [`ca`] >> solve >>
    strip_tac >> qexists_tac `ca` >> simp []
  end
QED
