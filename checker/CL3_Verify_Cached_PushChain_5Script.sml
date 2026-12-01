Theory CL3_Verify_Cached_PushChain_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env CLT3_Cached_CheckerC
  CLT_Kernel_Name CLT_Kernel_CoreDefs CLT3_Kernel_Env CLT3_Cached_StateC CLT3_Kernel_Inductives_BlockTail
  CLT3_Kernel_CheckerBase CLT3_Cached_IndBlock CL_Kernel_Name_1 CL3_Verify_Cached_DeclPushes_1
  CL3_Verify_Cached_DeclPushes_2 CL3_Verify_Cached_DeclPushes_3 CL3_Verify_Cached_DeclPushes_4
  CL3_Verify_Cached_DeclPushes_5 CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2
  CL3_Verify_Inductives_DirectInv_3 CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Install_1
  CL3_Verify_Cached_WalkersC_1 CL3_Verify_Cached_PushChain_1 CL3_Verify_Cached_PushChain_2
  CL3_Verify_Cached_PushChain_3 CL3_Verify_Cached_PushChain_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem push_block_delta[local]:
  !(p:CL_BlockShape) (Q:CL_ProjTable list) env fe.
    CL_FEnv_ok fe /\ CL_Cached_PushChain env fe /\
    (!m. MEM m p.members ==> m.declared = m.cvT) /\
    CL_blockTables p p.members = SOME Q /\
    ALL_DISTINCT (CL_BlockShape_memberNames p) /\
    ALL_DISTINCT (MAP (\c. (FST c).name) (CL_BlockShape_allCtors p)) /\
    ALL_DISTINCT (MAP (\r. r.cvR.name) p.recs) /\
    (!n. MEM n (CL_BlockShape_memberNames p) ==> CL_FEnv_findQ fe n = NONE) /\
    (!n. MEM n (MAP (\c. (FST c).name) (CL_BlockShape_allCtors p)) ==>
         ~MEM n (CL_BlockShape_memberNames p) /\ CL_FEnv_findQ fe n = NONE) /\
    (!n. MEM n (MAP (\r. r.cvR.name) p.recs) ==>
         ~MEM n (CL_BlockShape_memberNames p) /\
         ~MEM n (MAP (\c. (FST c).name) (CL_BlockShape_allCtors p)) /\
         CL_FEnv_findQ fe n = NONE) ==>
    CL_Cached_PushChain env (CL_FEnv_pushDelta (CL_blockConstants p) Q fe)
Proof
  rpt gen_tac >> strip_tac >>
  ‘MAP (\(m:CL_MemberShape). m.declared.name) p.members =
     CL_BlockShape_memberNames p’ by
    (simp [CL_BlockShape_memberNames_def, MAP_CONG]) >>
  ‘!n. CL_FEnv_findQ fe n = CL_Env_findQ fe.env n’ by
    metis_tac [CL_Cached_PushChain_findQ] >>
  ‘!n. CL_FEnv_findQ fe n = NONE ==> CL_Env_findQ env n = NONE’ by
    metis_tac [CL_Cached_PushChain_findQ_none] >>
  ‘CL_Cached_FreshNames fe.env (MAP CL_ConstantInfo_name (CL_blockConstants p))’ by
    (asm_simp_tac (srw_ss()) [CL_Cached_FreshNames_def,
       SIMP_RULE std_ss [ETA_THM] CL_Cached_blockConstants_names,
       ALL_DISTINCT_APPEND, MEM_APPEND] >> metis_tac []) >>
  simp [CL_FEnv_pushDelta_def] >> irule CL_Cached_PushChain_pushTables >>
  simp [CL_FEnv_ok_pushAll, SIMP_RULE std_ss [ETA_THM] CL_Cached_PushChain_pushAll] >>
  rpt strip_tac >>
  drule_then (drule_then strip_assume_tac) CL_blockTables_names >>
  rename1 ‘MEM m p.members’ >>
  ‘MEM m.cvT.name (CL_BlockShape_memberNames p)’ by
    (simp [CL_BlockShape_memberNames_def, MEM_MAP] >> qexists_tac ‘m’ >> simp []) >>
  metis_tac []
QED


(* Lean: ConLeche.Cached.checkBlockKS_push  Verify_Cached_PushChain.lean:422 *)
Theorem CL_Cached_checkBlockKS_push:
  !(mode:CL_CheckMode) (env:CL_Env) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    CL_Cached_PushChain env fe ==>
    (!(block:CL_ConstantInfo list) (p:CL_BlockShape).
       (!(ms:CL_MemberShape). MEM ms p.members ==> ms.declared = ms.cvT) ==>
       CL_Cached_Yields (CL_Cached_checkBlockKS mode fe block p)
         (\(fe':CL_FEnv). CL_Cached_PushChain env fe'))
Proof
  rpt gen_tac >> strip_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  simp [CL_Cached_Yields_def, CL_Cached_checkBlockKS_def,
        CL_Cached_blockTablesC_eq, CL_Cached_blockIsRecC_eq, CL_Cached_blockConstantsC_eq,
        CL_StateT_if_apply] >> rpt gen_tac >>
  IF_CASES_TAC >> simp [CL_StateT_bind_ok, CL_StateT_throw_apply] >>
  IF_CASES_TAC >> simp [CL_StateT_bind_ok, CL_StateT_throw_apply,
                        CL_StateT_pure_apply] >> strip_tac >> gvs [] >>
  ‘CL_Cached_SameMembers p.members ms’ by
    metis_tac [REWRITE_RULE [CL_Cached_Yields_def] CL_Cached_reduceMembersS_same] >>
  drule_all_then strip_assume_tac CL_Cached_sameMembers_names >>
  qabbrev_tac ‘p1 = <| members := ms; recs := p.recs; nP := p.nP; elim := p.elim;
                       resSort := p.resSort; large := p.large; isProp := p.isProp |>’ >>
  ‘p1.members = ms /\ p1.recs = p.recs /\ p1.nP = p.nP’ by
    simp [Abbr‘p1’] >>
  ‘CL_BlockShape_allCtors p1 = CL_BlockShape_allCtors p’ by
    simp [CL_BlockShape_allCtors_def] >>
  ‘ALL_DISTINCT (MAP (\(x:CL_MemberShape). x.cvT.name) p1.members)’ by
    fs [CL_BlockShape_memberNames_def] >>
  ‘MAP (\(x:CL_MemberShape). x.declared.name) p1.members =
     MAP (\(x:CL_MemberShape). x.cvT.name) p1.members’ by simp [] >>
  drule_all_then (strip_assume_tac o CONV_RULE (DEPTH_CONV BETA_CONV))
    (REWRITE_RULE [CL_Cached_Yields_def] CL_Cached_checkBlockPassS_push) >>
  drule_then (assume_tac o CONV_RULE (DEPTH_CONV BETA_CONV))
    (REWRITE_RULE [CL_Cached_Yields_def] CL_Cached_Yields_unwrapOr) >>
  drule_then strip_assume_tac
    (REWRITE_RULE [CL_Cached_Yields_def] CL_Cached_checkBlockTailS_fresh) >>
  ‘CL_BlockShape_memberNames p = MAP (\(x:CL_MemberShape). x.cvT.name) p1.members’ by
    simp [CL_BlockShape_memberNames_def] >>
  ‘ALL_DISTINCT (MAP (\(x:CL_RecShape). x.cvR.name) p.recs)’ by metis_tac [] >>
  ‘q.env1 = CL_mkFEnv q.env1.env’ by fs [CL_Cached_PushChain_def] >>
  ‘CL_FEnv_ok q.env1’ by
    qpat_x_assum ‘q.env1 = _’ (fn th => simp [Once th, CL_FEnv_ok_mkFEnv]) >>
  ‘FLAT (MAP SND (CL_BlockShape_ctorGroups q.p)) = CL_BlockShape_allCtors p’ by
    fs [CL_BlockShape_ctorGroups_def, CL_BlockShape_allCtors_def, MAP_MAP_o, o_DEF] >>
  ‘!n. MEM n (MAP (\(x:CL_MemberShape). x.cvT.name) p1.members) ==>
       CL_FEnv_findQ fe n = NONE’ by
    (simp [MEM_MAP] >> metis_tac []) >>
  ‘!n. MEM n (MAP (\(c:CL_ConstantVal # num). (FST c).name) (CL_BlockShape_allCtors p)) ==>
       CL_FEnv_findQ q.env1 n = NONE’ by
    (simp [MEM_MAP] >> metis_tac []) >>
  ‘!n. MEM n (MAP (\(r:CL_RecShape). r.cvR.name) p.recs) ==>
       CL_FEnv_findQ (CL_Cached_consBlockCtorsF q.p.nP (CL_BlockShape_ctorGroups q.p) q.env1) n = NONE’ by
    (simp [MEM_MAP] >> metis_tac []) >>
  ‘!n. MEM n (MAP (\(r:CL_RecShape). r.cvR.name) p.recs) ==>
       ~MEM n (CL_BlockShape_memberNames p) /\
       ~MEM n (MAP (\(c:CL_ConstantVal # num). (FST c).name) (CL_BlockShape_allCtors p)) /\
       CL_FEnv_findQ fe n = NONE’ by
    (rpt strip_tac >>
     ‘CL_FEnv_findQ (CL_Cached_consBlockCtorsF q.p.nP (CL_BlockShape_ctorGroups q.p) q.env1) n = NONE’ by
       metis_tac [] >>
     drule_all_then strip_assume_tac CL_Cached_consBlockCtorsF_findQ_none >>
     metis_tac []) >>
  irule push_block_delta >> rpt conj_tac >> metis_tac []
QED
