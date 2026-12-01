Theory CL3_Model_Inductives_TargetNodeSem_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Term_Syntax CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT3_Kernel_Env
  CLT_Kernel_ExprOps CLT3_Kernel_Inductives_BlockInstall CLT_Semantics_Sat CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Model_Rules_Motive CLT_Verify_Shift CLT_Model_Currency CLT_Verify_Denote
  CLT_Verify_InferLeaves CL3_Kernel_Inductives_Positivity_1 CL3_Model_CtxOkP_1 CL3_Model_Inductives_ContSem_1
  CL3_Model_Inductives_ContSem_2 CL3_Model_Inductives_ContSem_3 CL3_Model_Inductives_ContSem_4
  CL3_Model_Inductives_ContSem_5 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Capstone_1 CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3 CL3_Model_Inductives_BlockStageCtors_4
  CL3_Model_Inductives_PosDerivNodes_1 CL3_Model_Inductives_PosDerivNodes_2
  CL3_Model_Inductives_PosDerivNodes_3 CL3_Model_Inductives_PosDerivNodes_4
  CL3_Model_Inductives_PosDerivNodes_5 CL3_Kernel_TypeChecker_1 CL3_Model_Inductives_BlockPosRun_1
  CL3_Model_Inductives_BlockPosRun_2 CL3_Model_Inductives_BlockPosRun_3 CL3_Model_Inductives_BlockPosRun_4
  CL3_Model_Inductives_BlockPosRun_5 CL3_Model_Inductives_BlockPosRun_6 CL3_Model_Inductives_BlockPosRun_7
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_BlockAbsRead_1 CL3_Model_Inductives_FormerInEnv_1
  CL3_Model_Inductives_FormerInEnv_2 CL3_Verify_Inductives_PosNodes_1 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10
  CL3_Model_Inductives_TargetNodeSem_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Instantiate quantifiers separated by implications, collecting premises. *)
fun node_sem_inst th [] =
      let val hs = hyp th
          val h = list_mk_conj hs
          fun proofs [_] pr = [pr]
            | proofs (_::rest) pr = CONJUNCT1 pr :: proofs rest (CONJUNCT2 pr)
            | proofs [] _ = []
      in DISCH h (List.foldl (fn (pr,pf) => PROVE_HYP pr pf) th
                   (proofs hs (ASSUME h))) end
  | node_sem_inst th (args::more) =
      node_sem_inst (UNDISCH (ISPECL args th)) more;

fun node_sem_mp_tac th specs (g as (asl,w)) =
  mp_tac (node_sem_inst th
    (map (map (Parse.parse_in_context (free_varsl (w::asl)))) specs)) g;

(* Lean: ConLeche.Model.memberCtor_nodesSem  Model_Inductives_TargetNodeSem.lean:103 *)
Theorem CL_Model_memberCtor_nodesSem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mk) /\ CL_Model_EnvModelM L env (FST mk) (SND mk) ==>
       (!(FF:num) (d:'V CL_Model_BlockData) (lps:CL_Name list) (formers:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool).
          CL_Model_BlockNamesOk d formers ==>
          CL_Model_BlockHoleCtxFacts L env (FST mk) d lps formers p1 isRec ==>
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
                CL_Model_ContCover L env (SND mk) (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) ==>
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
                               (!(psi:CL_Name -> num).
                                  CL_Model_NodesSem L env (FST mk) psi
                                    (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env))
                                    (REVERSE (CL_Model_BlockData_holeCtx d psi))
                                    ts))))))))))
Proof
  rpt strip_tac >>
  `CL_Model_Rules_RulesInputs L env (FST mk) psi` by
    (node_sem_mp_tac CL_Model_Rules_RulesInputs_ofSem
      [[`L`], [`env`, `mk`]] >> simp []) >>
  node_sem_mp_tac CL_Model_blockCtorCrest
    [[`L`], [`env`, `FST mk`], [`psi`],
     [`FF`, `d`, `lps`, `formers`, `p1`, `isRec`], [], [`p`], [], [], [], [],
     [`cvTa0`, `fvsP`, `rest`, `holes`], [], [], [`c`, `j`, `ctor`], [], [],
     [`crest`], [`ty`], [`u`], [`tyN`, `ksD`, `ts`]] >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `LENGTH (REVERSE (CL_Model_BlockData_holeCtx d psi)) =
     CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0` by
    fs [CL_Model_CtxOkP_def] >>
  qpat_x_assum `CL_MemberCtorD _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_MemberCtorD_def]) >>
  node_sem_mp_tac CL_Model_posD_nodeSem
    [[`L`], [`env`, `psi`, `mk`], [],
     [`CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)`],
     [`FF`, `REVERSE (CL_Model_BlockData_holeCtx d psi)`],
     [`CL_PosJ_tele []
          (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0)
          (SND ctor) 0 crest ksD nds cur`, `ts`]] >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  REWRITE_TAC [CL_Model_NodeJ_def] >>
  impl_tac >- simp [] >>
  qpat_x_assum `CL_NestCtx_hiAt _ 0 = _`
    (fn th => REWRITE_TAC [LENGTH, ADD_CLAUSES, th]) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then
    [`REVERSE (CL_Model_BlockData_holeCtx (d : 'V CL_Model_BlockData) psi)`, `ca`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  simp [CL_Model_stackCtx_def]
QED

(* Lean: ConLeche.Model.seed_nodesSem  Model_Inductives_TargetNodeSem.lean:142 *)
Theorem CL_Model_seed_nodesSem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mk) /\ CL_Model_EnvModelM L env (FST mk) (SND mk) ==>
       (!(FF:num) (d:'V CL_Model_BlockData) (lps:CL_Name list) (formers:CL_ConstantVal list) (p1:CL_BlockShape) (isRec:bool).
          CL_Model_BlockNamesOk d formers ==>
          CL_Model_BlockHoleCtxFacts L env (FST mk) d lps formers p1 isRec ==>
          (!(p:CL_BlockShape).
             CL_BlockShape_memberNames p = d.memberNames ==>
             MAP (\(x:CL_MemberShape). x.cvT) p.members = formers ==>
             p.nP = d.nP ==>
             d.k = LENGTH d.memberNames ==>
             (!(cvTa0:CL_ConstantVal) (fvsP:CL_Expr list) (rest:CL_Expr) (holes:CL_Expr list).
                CL_List_headQ formers = SOME cvTa0 ==>
                CL_openPisAtFvars p.nP cvTa0.type 0 = SOME (fvsP, rest) ==>
                CL_nestHoles (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) = SOME holes ==>
                CL_Model_ContCover L env (SND mk) (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) ==>
                (!(key:CL_NestKey) (ts:CL_PosTree list).
                   CL_PosD (CL_fueledOps CL_CheckMode_verified FF) env
                     (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env))
                     (CL_PosJ_seed key)
                     ts ==>
                   (!(psi:CL_Name -> num).
                      CL_Model_NodesSem L env (FST mk) psi (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env))
                        (REVERSE (CL_Model_BlockData_holeCtx d psi))
                        ts))))))
Proof
  rpt strip_tac >>
  `CL_Model_Rules_RulesInputs L env (FST mk) psi` by
    (node_sem_mp_tac CL_Model_Rules_RulesInputs_ofSem
      [[`L`], [`env`, `mk`]] >> simp []) >>
  qpat_x_assum `CL_Model_BlockHoleCtxFacts _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_BlockHoleCtxFacts_def]) >>
  node_sem_mp_tac CL_Model_blockHoleCtx_canon
    [[`L`], [`env`, `FST mk`], [`psi`, `d`, `formers`, `p1`, `isRec`], [], [],
     [`p`], [], [], [], [`cvTa0`, `fvsP`, `rest`, `holes`], [], []] >>
  impl_tac >- (simp [] >> metis_tac []) >>
  disch_tac >>
  `CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) 0 = d.nP + d.k` by
    simp [CL_NestCtx_hiAt_def, CL_BlockShape_nestCtx_def] >>
  `LENGTH (REVERSE (CL_Model_BlockData_holeCtx d psi)) = d.nP + d.k` by
    (qpat_x_assum `!x. _ ==> CL_Model_CtxOkP _ _ _ _ _ _ _ /\ _`
       (qspec_then `CL_Expr_sort CL_Level_zero` mp_tac) >>
     simp [CL_Expr_fvarLeaves_def, CL_Model_CtxOkP_def]) >>
  node_sem_mp_tac CL_Model_posD_nodeSem
    [[`L`], [`env`, `psi`, `mk`], [],
     [`CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)`],
     [`FF`, `REVERSE (CL_Model_BlockData_holeCtx d psi)`],
     [`CL_PosJ_seed key`, `ts`]] >>
  impl_tac >- simp [] >>
  simp [CL_Model_NodeJ_def] >>
  disch_then irule >> rpt strip_tac >>
  `CL_SeedLeaves (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) x` by
    metis_tac [CL_posD_seed_leaves] >>
  qpat_x_assum `CL_SeedLeaves _ x`
    (mp_tac o Q.SPEC `holes` o REWRITE_RULE [CL_SeedLeaves_def]) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  simp [CL_BlockShape_nestCtx_def] >>
  disch_tac >>
  qpat_x_assum `!y. _ ==> CL_Model_CtxOkP _ _ _ _ _ _ _ /\ _`
    (qspec_then `x` mp_tac) >> simp []
QED
