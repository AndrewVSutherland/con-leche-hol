Theory CL3_Model_Inductives_BlockPosRun_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CheckerBase CLT3_Kernel_Env
  CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_Tower_TowerKit
  CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_EnvWF CLT_Verify_InferLeaves CLT_Verify_Shift CLT_Model_Rules_Inputs CLT_Model_Rules_Motive
  CLT_SetTheory_Derive_Graphs CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CL_Verify_Denote_IndFrame_1 CL_Verify_Denote_ErasedEq_1 CL_Verify_Subst_1
  CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_Positivity_1 CL3_Model_CtxOkP_1
  CL3_Model_Inductives_BlockAbsRead_1 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3 CL3_Model_Inductives_BlockStageCtors_4
  CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Inductives_DirectInv_1
  CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_Inductives_PosDerivFun_1
  CL3_Verify_Inductives_PosDerivFun_2 CL3_Verify_Inductives_PosDerivFun_3 CL3_Verify_Inductives_PosDerivInv_1
  CL3_Verify_Inductives_PosDerivInv_2 CL3_Verify_Inductives_PosDerivInv_3 CL3_Verify_Inductives_PosDerivInv_4
  CL3_Verify_Inductives_PosDerivInv_5 CL3_Verify_Inductives_PosDerivInv_6 CL3_Verify_Inductives_PosDerivInv_7
  CL3_Verify_Inductives_PosDerivInv_8 CL3_Verify_Inductives_PositivityInv_1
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
  CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2 CL3_Model_Inductives_BlockPosRun_1
  CL3_Model_Inductives_BlockPosRun_2 CL3_Model_Inductives_BlockPosRun_3 CL3_Model_Inductives_BlockPosRun_4
  CL3_Model_Inductives_BlockPosRun_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockCtorHoleCtx  Model_Inductives_BlockPosRun.lean:606 *)
Theorem CL_Model_blockCtorHoleCtx:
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
                CL_BlockShape_lps p = lps ==>
                MAP (\(x:CL_MemberShape). x.cvT) p.members = formers ==>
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
                                  d.nfFF c j = tyN ==>
                                  (?(abD:CL_Term_Term list) (abN:CL_Term_Term list).
                                     CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0 =
                                       d.nP + d.k /\
                                     CL_Verify_denote m env psi (d.nP + d.k) crest =
                                       SOME
                                         (CL_Semantics_mkPisAV abD
                                            (CL_Term_Term_mkAppN
                                               (CL_Term_Term_bvar (SND ctor + (d.k - 1 - c)))
                                               (CL_Model_BlockData_absE d psi c j))) /\
                                     CL_Verify_denote m env psi (d.nP + d.k) tyN =
                                       SOME
                                         (CL_Semantics_mkPisAV abN
                                            (CL_Term_Term_mkAppN
                                               (CL_Term_Term_bvar (SND ctor + (d.k - 1 - c)))
                                               (CL_Model_BlockData_absE d psi c j))) /\
                                     abN = CL_Model_BlockData_absF d psi c j /\
                                     LENGTH abD = SND ctor /\
                                     LENGTH abN = SND ctor /\
                                     CL_Model_Rules_Frame (d.nP + d.k) crest /\
                                     CL_Model_CtxOkP L env m psi (d.nP + d.k)
                                       (REVERSE (CL_Model_BlockData_holeCtx d psi))
                                       crest /\
                                     CL_Model_Rules_GradedTy L (REVERSE (CL_Model_BlockData_holeCtx d psi))
                                       (CL_Semantics_mkPisAV abD
                                          (CL_Term_Term_mkAppN (CL_Term_Term_bvar (SND ctor + (d.k - 1 - c)))
                                             (CL_Model_BlockData_absE d psi c j))) /\
                                     CL_Model_Rules_Frame (d.nP + d.k) tyN /\
                                     CL_Model_CtxOkP L env m psi (d.nP + d.k)
                                       (REVERSE (CL_Model_BlockData_holeCtx d psi))
                                       tyN /\
                                     CL_Model_Rules_GradedTy L (REVERSE (CL_Model_BlockData_holeCtx d psi))
                                       (CL_Semantics_mkPisAV abN
                                          (CL_Term_Term_mkAppN (CL_Term_Term_bvar (SND ctor + (d.k - 1 - c)))
                                             (CL_Model_BlockData_absE d psi c j))) /\
                                     CL_Semantics_FieldsEqOn L (REVERSE (CL_Model_BlockData_holeCtx d psi))
                                       abD
                                       abN /\
                                     (!(rhop:num -> 'V).
                                        CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
                                        (!(X:num -> 'V).
                                           CL_SetTheory_InTupleSpaceU L ((CL_Model_BlockData_toLfp d).w psi)
                                             (CL_Model_BlockData_toLfp d).N
                                             (CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop)
                                             X ==>
                                           CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_holeCtx d psi))
                                             (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop
                                                X))))))))))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_BlockHoleCtxFacts _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_BlockHoleCtxFacts_def]) >>
  qpat_x_assum `!c j ctor. _ ==> CL_Model_BlockCtorRead _ _ _ _ _ _ _ _ /\ _`
    (mp_tac o Q.SPECL [`c`,`j`,`ctor`]) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  PURE_REWRITE_TAC [CL_Model_BlockAbsRead_def] >>
  strip_tac >>
  first_x_assum (fn th =>
    if can (dest_exists o snd o dest_forall o concl) th then
      strip_assume_tac (Q.SPEC `psi` th) else NO_TAC) >>
  mp_tac (Q.SPECL [`CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)`,
                   `holes`, `(FST (ctor:CL_ConstantVal # num)).type`, `crest`] CL_Model_canonCrest_of_walk) >>
  impl_tac >- (
    simp [CL_BlockShape_nestCtx_def] >> rpt strip_tac >>
    drule CL_openPisAtFvars_index >> simp [] >> metis_tac []) >>
  impl_tac >- (
    simp [CL_BlockShape_nestCtx_def] >>
    drule CL_Verify_openPisAtFvars_length >> metis_tac []) >>
  impl_tac >- (
    rpt strip_tac >>
    `t < LENGTH (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)).names` by (
      drule CL_nestHoles_length >> fs [oEL_EQ_EL]) >>
    drule CL_nestHoles_getElemQ >>
    disch_then (qspec_then `t` mp_tac) >>
    impl_tac >- first_assum ACCEPT_TAC >>
    strip_tac >> qexists_tac `ty'` >> fs []) >>
  impl_tac >- (
    qpat_x_assum `CL_nestCrest _ _ _ _ _ = SOME crest` mp_tac >>
    SIMP_TAC (srw_ss ()) [CL_BlockShape_nestCtx_def] >> disch_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `CL_Expr_ErasedEq crest A` by (
    qpat_x_assum `CL_nestCanonCrest (CL_BlockShape_nestCtx _ _ _).names _ _ _ = SOME _`
      mp_tac >>
    simp [CL_BlockShape_nestCtx_def] >> metis_tac [SOME_11]) >>
  qabbrev_tac `B0 = CL_Term_Term_mkAppN
    (CL_Term_Term_bvar (SND ctor + (d.k - 1 - c))) (CL_Model_BlockData_absE d psi c j)` >>
  `CL_Verify_denote m env psi (d.nP + d.k) crest = SOME (CL_Semantics_mkPisAV abD B0)` by (
    drule CL_Verify_denote_erasedEq >> simp [Abbr `B0`]) >>
  `CL_Verify_denote m env psi (d.nP + d.k) tyN = SOME (CL_Semantics_mkPisAV abN B0)` by (
    gvs [Abbr `B0`]) >>
  `!t. t < d.k ==> !rho.
      CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho ==>
      CL_Semantics_Sat L (REVERSE (TAKE d.nP (d.ppsM t psi))) rho` by metis_tac [] >>
  let
    val premise = impl_tac >- first_assum ACCEPT_TAC
    fun args qs = disch_then (mp_tac o Q.SPECL qs)
  in
    mp_tac (Q.SPEC `L:'V CL_SetTheory_ops` CL_Model_blockWalkCtx) >>
    premise >> args [`env`,`m`] >> premise >> args [`psi`] >> premise >>
    args [`FF`,`d`,`formers`,`p1`,`isRec`] >> premise >> premise >> premise >>
    args [`p`] >> premise >> premise >> premise >> premise >>
    args [`cvTa0`,`fvsP`,`rest`,`holes`] >> premise >> premise >> premise >>
    args [`ctor`] >> premise >> premise >>
    args [`crest`] >> premise >> args [`ty`] >> premise >> args [`u`] >> premise >>
    args [`tyN`,`ksD`,`ts`] >> premise >>
    args [`CL_Semantics_mkPisAV abD B0`] >> premise >> strip_tac
  end >>
  `abD = abD' /\ B0 = B` by (
    irule CL_Model_mkPisAV_inj >> simp []) >>
  `abN = abN' /\ B0 = B` by (
    irule CL_Model_mkPisAV_inj >> simp [] >> metis_tac [SOME_11]) >>
  qexistsl_tac [`abD`,`abN`] >> gvs [Abbr `B0`]
QED
