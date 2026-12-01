Theory CL3_Semantics_Inductives_DeclBlock_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_CoreDefs CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_StreamRecs
  CLT3_Kernel_Inductives_BlockTail CLT3_Kernel_CheckerBase CL_Kernel_Name_1 CL3_Kernel_Inductives_BlockTail_1
  CL3_Verify_Inductives_StreamRecsInv_1 CL3_Verify_Inductives_StreamRecsInv_2
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_StreamRecs_1 CL3_Kernel_Install_1
  CL3_Verify_Inductives_BlockInv_1 CL3_Verify_Inductives_BlockInv_2 CL3_Verify_Inductives_BlockInv_3
  CL3_Verify_Inductives_BlockInv_4 CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_PositivityInv_1
  CL3_Verify_Inductives_PositivityInv_2 CL3_Verify_Inductives_PositivityInv_3 CL3_Verify_Cached_BlockPushes_1
  CL3_Verify_Cached_BlockPushes_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.DeclBlockRun  Semantics_Inductives_DeclBlock.lean:37 *)
Definition CL_Semantics_DeclBlockRun_def:
  (CL_Semantics_DeclBlockRun : num -> CL_Env -> CL_ConstantInfo list -> CL_BlockShape -> CL_Env -> bool)
    (FF:num)
    (env:CL_Env)
    (block:CL_ConstantInfo list)
    (p0:CL_BlockShape)
    (env2:CL_Env) <=>
    ALL_DISTINCT (MAP (\(x:CL_ConstantVal # num). (FST x).name) (CL_BlockShape_allCtors p0)) /\
    ALL_DISTINCT (CL_BlockShape_memberNames p0) /\
    (~MEM CL_boolTrueName (CL_BlockShape_memberNames p0) /\
     ~MEM CL_boolFalseName (CL_BlockShape_memberNames p0)) /\
    (?(isRec:bool) (env1:CL_Env) (p1:CL_BlockShape) (sortsss:CL_Level list list list) (ctx:CL_NestCtx) (holes:CL_Expr list) (rd:CL_ClassRead) (Ms:CL_TargetMajor list) (kinds:CL_NestFieldKind list list list) (nfs:CL_Expr list list) (pos:CL_NestState) (st:CL_NestState) (isorts:CL_Level list list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (Q:CL_ProjTable list).
       CL_checkBlockInds_CheckM (CL_fueledOps CL_CheckMode_verified FF) env p0 isRec =
         CL_Except_ok (env1, p1) /\
       CL_BlockCtorsRun CL_CheckMode_verified FF env1 env1 p1 p1.members sortsss /\
       CL_blockNestCtx_CheckM p1 (CL_Env_findQ env1) = CL_Except_ok (ctx, holes) /\
       CL_checkBlockClasses_CheckM (CL_fueledOps CL_CheckMode_verified FF) (CL_mkFEnv env1) p1 ctx.params =
         CL_Except_ok (rd, Ms) /\
       CL_PositivityRun (CL_fueledOps CL_CheckMode_verified FF) env1 (CL_Env_findQ env1) p1 kinds nfs pos /\
       CL_nestSeeds_CheckM (CL_fueledOps CL_CheckMode_verified FF) env1 ctx (CL_classSeeds ctx holes Ms) pos =
         CL_Except_ok st /\
       (isRec <=> CL_blockIsRec p0) /\
       CL_BlockIdxSortsRun CL_CheckMode_verified FF env1 p1 p1.members isorts /\
       CL_checkBlockRec_CheckM (CL_fueledOps CL_CheckMode_verified FF)
         (CL_consBlockCtors p1.nP (CL_BlockShape_ctorGroups p1) env1)
         p1
         (CL_blockNestedBit p1 kinds)
         ctx.params
         st.ctorNfs
         rd
         Ms
         block =
         CL_Except_ok out /\
       CL_streamKCheck_CheckM p1 p1.recs out = CL_Except_ok () /\
       CL_streamRecsCheck_CheckM (CL_fueledOps CL_CheckMode_verified FF)
         (CL_mkFEnv (CL_consBlockRecsT p1 0 out (CL_consBlockCtors p1.nP (CL_BlockShape_ctorGroups p1) env1)))
         p1.recs
         out =
         CL_Except_ok () /\
       CL_blockTables p1 p1.members = SOME Q /\
       CL_checkBlockTables_CheckM (CL_consBlockCtors p1.nP (CL_BlockShape_ctorGroups p1) env1) Q =
         CL_Except_ok () /\
       env2 =
         CL_Env_pushDelta
           (CL_consBlockRecsT p1 0 (CL_streamRecs p1.recs out)
              (CL_consBlockCtors p1.nP (CL_BlockShape_ctorGroups p1) env1))
           []
           Q)
End

(* Lean: ConLeche.Semantics.BlockRun  Semantics_Inductives_DeclBlock.lean:94 *)
Definition CL_Semantics_BlockRun_def:
  (CL_Semantics_BlockRun : num -> CL_Env -> CL_ConstantInfo list -> CL_BlockShape -> CL_Env -> bool)
    (FF:num)
    (env:CL_Env)
    (block:CL_ConstantInfo list)
    (p0:CL_BlockShape)
    (env2:CL_Env) <=>
    ?(ms:CL_MemberShape list).
      CL_reduceMembers_CheckM (CL_fueledOps CL_CheckMode_verified FF) env p0.nP p0.members = CL_Except_ok ms /\
      (!(m:CL_MemberShape). MEM m ms ==> CL_MemberAt FF env p0.nP m) /\
      MAP (\(x:CL_MemberShape). x.declared) ms = MAP (\(x:CL_MemberShape). x.declared) p0.members /\
      CL_Semantics_DeclBlockRun FF env block
        (<| members := ms ; recs := p0.recs ; nP := p0.nP ; elim := p0.elim ; resSort := p0.resSort ; large := p0.large ; isProp := p0.isProp |> : CL_BlockShape)
        env2
End

Theorem blockRun_exists_ctors:
  !g l. EXISTS g (MAP (\m:CL_MemberShape. m.ctors) l) = EXISTS (\m. g m.ctors) l
Proof
  simp [EXISTS_MAP]
QED

Theorem blockRun_withSort_lps_nP:
  !p s. CL_BlockShape_lps (CL_BlockShape_withSort p s) = CL_BlockShape_lps p /\
        (CL_BlockShape_withSort p s).nP = p.nP
Proof
  simp [CL_BlockShape_lps_def, CL_BlockShape_withSort_def]
QED

(* Lean: ConLeche.Semantics.blockRun_of  Semantics_Inductives_DeclBlock.lean:103 *)
Theorem CL_Semantics_blockRun_of:
  !(FF:num) (env:CL_Env) (env2:CL_Env) (block:CL_ConstantInfo list) (p0:CL_BlockShape).
    (!(m:CL_MemberShape). MEM m p0.members ==> m.declared = m.cvT) ==>
    CL_checkBlock_CheckM (CL_fueledOps CL_CheckMode_verified FF) env block p0 = CL_Except_ok env2 ==>
    CL_Semantics_BlockRun FF env block p0 env2
Proof
  rpt gen_tac >> strip_tac >> disch_tac >>
  qpat_x_assum `CL_checkBlock_CheckM _ _ _ _ = _` mp_tac >>
  simp [CL_checkBlock_CheckM_def] >>
  Cases_on `ALL_DISTINCT (MAP (\(x:CL_ConstantVal # num). (FST x).name)
                      (CL_BlockShape_allCtors p0)) /\
            ALL_DISTINCT (CL_BlockShape_memberNames p0)` >>
  Cases_on `~MEM CL_boolTrueName (CL_BlockShape_memberNames p0) /\
            ~MEM CL_boolFalseName (CL_BlockShape_memberNames p0)` >>
  simp [CL_Except_bind_ok] >> strip_tac >>
  drule_all CL_reduceMembers_inv >> strip_tac >>
  drule_all CL_blockInstall_reduced >> strip_tac >>
  rename1 `CL_reduceMembers_CheckM _ _ _ _ = CL_Except_ok ms` >>
  rename1 `CL_checkBlockPass_CheckM _ _ _ _ = CL_Except_ok q` >>
  rename1 `CL_checkBlockTail_CheckM _ _ _ Q = CL_Except_ok _` >>
  qabbrev_tac `pr = (<| members := ms ; recs := p0.recs ; nP := p0.nP ;
    elim := p0.elim ; resSort := p0.resSort ; large := p0.large ; isProp := p0.isProp |> : CL_BlockShape)` >>
  drule CL_checkBlockPass_inv >> strip_tac >>
  drule CL_checkBlockInds_members >> strip_tac >>
  `CL_BlockShape_allCtors pr = CL_BlockShape_allCtors p0` by
    fs [Abbr `pr`, CL_BlockShape_allCtors_def] >>
  `CL_BlockShape_memberNames pr = CL_BlockShape_memberNames p0` by
    fs [Abbr `pr`, CL_BlockShape_memberNames_def] >>
  `CL_blockIsRec pr = CL_blockIsRec p0` by
    (simp [CL_blockIsRec_def] >>
     ONCE_REWRITE_TAC [GSYM blockRun_exists_ctors] >>
     fs [Abbr `pr`]) >>
  `CL_BlockShape_lps q.p = CL_BlockShape_lps pr /\ q.p.nP = pr.nP` by
    (drule CL_checkBlockInds_shape >> strip_tac >>
     qpat_x_assum `q.p = CL_BlockShape_withSort _ _`
       (fn th => REWRITE_TAC [th, blockRun_withSort_lps_nP])) >>
  `CL_blockTables p0 p0.members = SOME Q` by
    (qpat_x_assum `CL_unwrapOr_CheckM _ _ = CL_Except_ok _` mp_tac >>
     Cases_on `CL_blockTables p0 p0.members` >> simp [CL_unwrapOr_CheckM_def]) >>
  drule CL_checkBlockTail_inv >> strip_tac >>
  `pr.members = ms` by simp [Abbr `pr`] >>
  `CL_blockTables q.p ms = CL_blockTables pr ms` by
    (qspecl_then [`q.p`, `pr`] mp_tac CL_blockTables_congr >>
     impl_tac >- ASM_REWRITE_TAC [] >>
     impl_tac >- ASM_REWRITE_TAC [] >>
     disch_then (qspecl_then [`ms`, `ms`] mp_tac) >> simp []) >>
  `CL_blockTables q.p q.p.members = SOME Q` by fs [] >>
  `env2 = CL_Env_pushDelta
     (CL_consBlockRecsT q.p 0 (CL_streamRecs q.p.recs out)
        (CL_consBlockCtors q.p.nP (CL_BlockShape_ctorGroups q.p) q.env1)) [] Q` by
    (qspecl_then [`FF`, `env`, `q.env1`, `block`, `pr`, `q.p`, `q.params`,
       `q.tbl`, `q.rd`, `q.cls`, `CL_blockNestedBit q.p q.kinds`, `out`, `Q`]
       mp_tac CL_blockInstall_of_checks >>
     impl_tac >- ASM_REWRITE_TAC [] >>
     impl_tac >- ASM_REWRITE_TAC [] >>
     impl_tac >- ASM_REWRITE_TAC [GSYM CL_checkBlockRec_CheckM_def] >>
     impl_tac >- ASM_REWRITE_TAC [] >>
     disch_then (qspec_then `CL_mkFEnv (CL_consBlockRecsT q.p 0 out
       (CL_consBlockCtors q.p.nP (CL_BlockShape_ctorGroups q.p) q.env1))` mp_tac) >>
     fs [CL_FEnv_ok_mkFEnv]) >>
  `CL_checkBlockRec_CheckM (CL_fueledOps CL_CheckMode_verified FF)
     (CL_consBlockCtors q.p.nP (CL_BlockShape_ctorGroups q.p) q.env1)
     q.p (CL_blockNestedBit q.p q.kinds) ctx.params st.ctorNfs q.rd q.cls block =
     CL_Except_ok out` by
    (qpat_x_assum `q.params = _` (fn th => REWRITE_TAC [GSYM th]) >>
     qpat_x_assum `q.tbl = _` (fn th => REWRITE_TAC [GSYM th]) >>
     qpat_x_assum `CL_checkBlockRec_CheckM _ _ _ _ _ _ _ _ _ = _` ACCEPT_TAC) >>
  REWRITE_TAC [CL_Semantics_BlockRun_def] >>
  qexists_tac `ms` >> simp [] >>
  qpat_x_assum `Abbrev (pr = _)`
    (fn th => REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  REWRITE_TAC [CL_Semantics_DeclBlockRun_def] >>
  conj_tac >- fs [] >> conj_tac >- fs [] >> conj_tac >- fs [] >>
  qexistsl_tac [`CL_blockIsRec p0`, `q.env1`, `q.p`, `sortsss`, `ctx`, `holes`,
               `q.rd`, `q.cls`, `q.kinds`, `nfs`, `pos`, `st`, `isorts`, `out`, `Q`] >>
  fs []
QED
