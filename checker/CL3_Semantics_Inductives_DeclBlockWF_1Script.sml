Theory CL3_Semantics_Inductives_DeclBlockWF_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Level CLT_Kernel_CoreDefs
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CL_Verify_Denote_IndFrame_1
  CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_RecCheck
  CLT_Kernel_Basis_Names CLT3_Kernel_Inductives_BlockInstall CLT_Kernel_ExprOps CLT3_Kernel_ExprOps
  CLT_Verify_EnvWF CLT3_Kernel_Inductives_StreamRecs CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_StreamRecsInv_1 CL3_Verify_Inductives_StreamRecsInv_2 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Kernel_Inductives_BlockTail_1
  CL3_Kernel_Inductives_StreamRecs_1 CL3_Kernel_Inductives_GenRec_1 CL3_Verify_Inductives_PositivityInv_1
  CL3_Verify_Inductives_PositivityInv_2 CL3_Verify_Inductives_PositivityInv_3
  CL3_Verify_Inductives_TargetAuxFire_1 CL3_Verify_Inductives_TargetAuxFire_2
  CL3_Verify_Inductives_TargetAuxFire_3 CL3_Verify_Inductives_TargetAuxFire_4
  CL3_Verify_Inductives_TargetAuxFire_5 CL3_Verify_Inductives_TargetAuxFire_6
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_CheckerBase_1 CL3_Verify_Inductives_RecCheckRun_1
  CL3_Verify_Inductives_RecCheckRun_2 CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2
  CL3_Verify_Cached_GenRecC_3 CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5
  CL3_Verify_Cached_GenRecC_6 CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8
  CL3_Verify_Cached_GenRecC_9 CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11
  CL3_Verify_Cached_GenRecC_12 CL3_Verify_Cached_GenRecC_13 CL3_Verify_Cached_GenRecC_14
  CL3_Verify_Cached_GenRecC_15 CL3_Verify_Cached_GenRecC_16 CL3_Verify_Cached_GenRecC_17
  CL3_Verify_Cached_GenRecC_18 CL3_Verify_Cached_GenRecC_19 CL3_Verify_Cached_GenRecC_20
  CL3_Verify_Cached_GenRecC_21 CL3_Verify_Cached_GenRecC_22 CL3_Verify_Cached_GenRecC_23
  CL3_Verify_Cached_GenRecC_24 CL3_Verify_Cached_GenRecC_25 CL3_Verify_Cached_GenRecC_26
  CL3_Verify_Cached_GenRecC_27 CL3_Verify_Cached_GenRecC_28 CL3_Verify_Cached_GenRecC_29
  CL3_Verify_Cached_GenRecC_30 CL3_Verify_Cached_GenRecC_31 CL3_Verify_Cached_GenRecC_32
  CL3_Verify_Cached_GenRecC_33 CL3_Verify_Cached_GenRecC_34 CL3_Verify_Cached_GenRecC_35
  CL3_Verify_Cached_GenRecC_36 CL3_Verify_Cached_GenRecC_37 CL3_Verify_Inductives_BlockWF_1
  CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4
  CL3_Semantics_Inductives_DeclBlock_1 CL3_Semantics_Inductives_DeclBlock_2 CL3_Verify_Inductives_DirectInv_1
  CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Verify_Cached_TargetRecC_1 CL3_Verify_Cached_TargetRecC_2
  CL3_Verify_Cached_TargetRecC_3 CL3_Verify_Cached_TargetRecC_4 CL3_Verify_Cached_TargetRecC_5
  CL3_Verify_Cached_TargetRecC_6 CL3_Verify_Cached_TargetRecC_7 CL3_Verify_Cached_TargetRecC_8
  CL3_Kernel_Install_1 CL3_Verify_Inductives_BlockInv_1 CL3_Verify_Inductives_BlockInv_2
  CL3_Verify_Inductives_BlockInv_3 CL3_Verify_Inductives_BlockInv_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem declBlock_classes_outParams:
  !mode FF fe p params rd Ms.
    CL_FEnv_ok fe ==>
    CL_checkBlockClasses_CheckM (CL_fueledOps mode FF) fe p params = CL_Except_ok (rd, Ms) ==>
    !M. MEM M Ms ==> CL_ClassOutParams p.nP M
Proof
  rpt strip_tac >>
  `?keys. CL_ClassesRun mode FF fe p params rd Ms keys` by
    metis_tac [CL_checkBlockClasses_run] >>
  fs [CL_ClassesRun_def] >>
  drule_all CL_classMajors_run >> strip_tac >>
  fs [MEM_EL] >>
  first_x_assum (qspecl_then [`n`, `EL n keys`] mp_tac) >>
  simp [oEL_THM, CL_ClassMajorRun_def] >> strip_tac >>
  drule CL_targetMajorOf_run >> strip_tac >>
  rw [CL_ClassOutParams_def] >>
  drule_all CL_TargetMajorRun_outside_facts >> strip_tac >> fs []
QED

(* Lean: ConLeche.Semantics.declBlockRun_recsWF  Semantics_Inductives_DeclBlockWF.lean:38 *)
Theorem CL_Semantics_declBlockRun_recsWF:
  !(FF:num) (env1:CL_Env) (envC:CL_Env).
    CL_EnvWF envC ==>
    (!(p1:CL_BlockShape) (block:CL_ConstantInfo list) (nestedBit:bool) (ctx:CL_NestCtx) (holes:CL_Expr list) (rd:CL_ClassRead) (Ms:CL_TargetMajor list) (tbl:CL_NestCtorNf list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
       CL_blockNestCtx_CheckM p1 (CL_Env_findQ env1) = CL_Except_ok (ctx, holes) ==>
       CL_checkBlockClasses_CheckM (CL_fueledOps CL_CheckMode_verified FF) (CL_mkFEnv env1) p1 ctx.params =
         CL_Except_ok (rd, Ms) ==>
       CL_checkBlockRec_CheckM (CL_fueledOps CL_CheckMode_verified FF) envC p1 nestedBit ctx.params tbl rd
         Ms
         block =
         CL_Except_ok out ==>
       CL_streamRecsCheck_CheckM (CL_fueledOps CL_CheckMode_verified FF)
         (CL_mkFEnv (CL_consBlockRecsT p1 0 out envC))
         p1.recs
         out =
         CL_Except_ok () ==>
       CL_EnvWF (CL_consBlockRecsT p1 0 (CL_streamRecs p1.recs out) envC))
Proof
  rpt strip_tac >>
  `LENGTH ctx.params = p1.nP` by
    (drule CL_blockNestCtx_inv >> strip_tac >>
     gvs [CL_BlockShape_nestCtx_def] >>
     metis_tac [CL_Verify_openPisAtFvars_length]) >>
  `!M. MEM M Ms ==> CL_ClassOutParams p1.nP M` by
    metis_tac [declBlock_classes_outParams, CL_FEnv_ok_mkFEnv] >>
  fs [CL3_Kernel_Inductives_BlockTail_1Theory.CL_checkBlockRec_CheckM_def] >>
  metis_tac [CL_Cached_streamRecs_recsWF]
QED

(* Lean: ConLeche.Semantics.declBlockRun_envWF  Semantics_Inductives_DeclBlockWF.lean:73 *)
Theorem CL_Semantics_declBlockRun_envWF:
  !(FF:num) (env:CL_Env) (env2:CL_Env) (block:CL_ConstantInfo list) (p0:CL_BlockShape).
    CL_EnvWF env ==>
    (!(ms:CL_MemberShape). MEM ms p0.members ==> CL_MemberDeclaredWF env ms) ==>
    CL_Semantics_DeclBlockRun FF env block p0 env2 ==>
    CL_EnvWF env2
Proof
  rw [CL_Semantics_DeclBlockRun_def] >>
  `CL_EnvWF env1` by (drule_all CL_direct_block_inds_wf >> simp []) >>
  qabbrev_tac `envC = CL_consBlockCtors p1.nP (CL_BlockShape_ctorGroups p1) env1` >>
  `CL_EnvWF envC` by
    (qunabbrev_tac `envC` >> simp [CL_BlockShape_ctorGroups_def] >>
     irule CL_direct_block_ctors_wf >> metis_tac []) >>
  qabbrev_tac `envR = CL_consBlockRecsT p1 0 (CL_streamRecs p1.recs out) envC` >>
  `CL_EnvWF envR` by
    (qunabbrev_tac `envR` >> irule CL_Semantics_declBlockRun_recsWF >> metis_tac []) >>
  simp [CL_Env_pushDelta_def] >>
  irule (Q.SPEC `envR` CL_EnvWF_pushTables) >> simp [] >>
  rpt strip_tac >>
  `CL_TableWF envC t` by
    (irule CL_checkStructProjTable_tableWF >> metis_tac [CL_checkBlockTables_inv]) >>
  irule (Q.SPECL [`envC`, `envR`] CL_TableWF_mono) >>
  qexists_tac `envC` >>
  simp [Abbr `envR`, CL_Cached_findQ_consBlockRecsT_le]
QED

(* Lean: ConLeche.Semantics.blockRun_envWF  Semantics_Inductives_DeclBlockWF.lean:91 *)
Theorem CL_Semantics_blockRun_envWF:
  !(FF:num) (env:CL_Env) (env2:CL_Env) (block:CL_ConstantInfo list) (p0:CL_BlockShape).
    CL_EnvWF env ==> CL_Semantics_BlockRun FF env block p0 env2 ==> CL_EnvWF env2
Proof
  rw [CL_Semantics_BlockRun_def] >>
  qmatch_asmsub_abbrev_tac `CL_Semantics_DeclBlockRun FF env block p env2` >>
  `!m. MEM m p.members ==> CL_MemberDeclaredWF env m` by
    (simp [Abbr `p`] >> metis_tac [CL_MemberAt_declaredWF]) >>
  metis_tac [CL_Semantics_declBlockRun_envWF]
QED
