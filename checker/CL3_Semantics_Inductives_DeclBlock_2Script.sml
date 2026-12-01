Theory CL3_Semantics_Inductives_DeclBlock_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_CoreDefs CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_StreamRecs
  CL3_Kernel_Inductives_BlockTail_1 CL3_Verify_Inductives_StreamRecsInv_1 CL3_Verify_Inductives_StreamRecsInv_2
  CL3_Verify_Inductives_BlockInv_1 CL3_Verify_Inductives_BlockInv_2 CL3_Verify_Inductives_BlockInv_3
  CL3_Verify_Inductives_BlockInv_4 CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_StreamRecs_1
  CL3_Kernel_Install_1 CL3_Kernel_Inductives_GenRec_1 CL3_Verify_Cached_BlockPushes_1
  CL3_Verify_Cached_BlockPushes_2 CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_PositivityInv_1 CL3_Verify_Inductives_PositivityInv_2
  CL3_Verify_Inductives_PositivityInv_3 CL3_Semantics_Inductives_DeclBlock_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.blockRun_env  Semantics_Inductives_DeclBlock.lean:188 *)
Theorem CL_Semantics_blockRun_env:
  !(FF:num) (env:CL_Env) (env2:CL_Env) (block:CL_ConstantInfo list) (p0:CL_BlockShape).
    (!(m:CL_MemberShape). MEM m p0.members ==> m.declared = m.cvT) ==>
    CL_Semantics_BlockRun FF env block p0 env2 ==>
    env2 = CL_Env_pushDelta env (CL_blockConstants p0) (CL_Option_getD (CL_blockTables p0 p0.members) [])
Proof
  simp [CL_Semantics_BlockRun_def, CL_Semantics_DeclBlockRun_def] >>
  rpt strip_tac >>
  drule_all CL_blockInstall_reduced >> strip_tac >>
  qabbrev_tac ‘p = (<| members := ms; recs := p0.recs; nP := p0.nP;
    elim := p0.elim; resSort := p0.resSort; large := p0.large;
    isProp := p0.isProp |> : CL_BlockShape)’ >>
  ‘CL_checkBlockInds_CheckM (CL_fueledOps CL_CheckMode_verified FF) env p
      (CL_blockIsRec p) = CL_Except_ok (env1,p1)’ by metis_tac [] >>
  ‘p1.members = p.members /\ p1.nP = p.nP /\ CL_BlockShape_lps p1 = CL_BlockShape_lps p’ by
    (drule CL_checkBlockInds_shape >> strip_tac >>
     simp [CL_BlockShape_withSort_def, CL_BlockShape_lps_def]) >>
  ‘CL_blockTables p1 p1.members = CL_blockTables p ms’ by
    (‘p.members = ms’ by simp [Abbr ‘p’] >>
     irule CL_blockTables_congr >> simp []) >>
  ‘CL_blockTables p0 p0.members = SOME Q’ by metis_tac [] >>
  fs [CL_Option_getD_def, CL_checkBlockRec_CheckM_def] >>
  qspecl_then [‘FF’, ‘env’, ‘env1’, ‘block’, ‘p’, ‘p1’, ‘ctx.params’,
    ‘st.ctorNfs’, ‘rd’, ‘Ms’, ‘CL_blockNestedBit p1 kinds’, ‘out’, ‘Q’]
    mp_tac CL_blockInstall_of_checks >>
  ntac 4 (impl_tac >- (simp [] >> first_assum ACCEPT_TAC)) >>
  disch_then (qspecl_then
    [‘CL_mkFEnv (CL_consBlockRecsT p1 0 out (CL_consBlockCtors p1.nP (CL_BlockShape_ctorGroups p1) env1))’]
    mp_tac) >>
  simp [CL_FEnv_ok_mkFEnv] >> metis_tac []
QED
