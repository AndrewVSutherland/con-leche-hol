Theory CL3_Model_Inductives_BlockRunFacts_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_Expr CLT_Kernel_CoreDefs CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_StreamRecs
  CLT_Kernel_Basis_Names CL3_Verify_Inductives_BlockShapeInv_1 CL3_Verify_Inductives_BlockShapeInv_2
  CL3_Verify_Inductives_BlockShapeInv_3 CL3_Kernel_Install_1 CL3_Verify_Cached_PushChain_1
  CL3_Verify_Cached_PushChain_2 CL3_Verify_Cached_PushChain_3 CL3_Verify_Cached_PushChain_4
  CL3_Verify_Cached_PushChain_5 CL3_Verify_Cached_PushChain_6 CL3_Kernel_Inductives_BlockTail_1
  CL3_Verify_Inductives_StreamRecsInv_1 CL3_Verify_Inductives_StreamRecsInv_2 CL3_Verify_Inductives_BlockWF_1
  CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4
  CL3_Verify_Inductives_BlockInv_1 CL3_Verify_Inductives_BlockInv_2 CL3_Verify_Inductives_BlockInv_3
  CL3_Verify_Inductives_BlockInv_4 CL3_Kernel_Inductives_BlockInstall_1 CL3_Semantics_Inductives_DeclBlock_1
  CL3_Semantics_Inductives_DeclBlock_2 CL3_Kernel_Inductives_StreamRecs_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Model_Inductives_BlockCover_1
  CL3_Model_Inductives_BlockCover_2 CL3_Model_Inductives_BlockCover_3 CL3_Model_Inductives_BlockCover_4
  CL3_Model_Inductives_BlockCover_5 CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2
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
  CL3_Verify_Cached_GenRecC_36 CL3_Verify_Cached_GenRecC_37 CL3_Verify_Cached_BlockPushes_1
  CL3_Verify_Cached_BlockPushes_2 CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Semantics_Inductives_BlockConsFind_1 CL3_Verify_Inductives_PositivityInv_1
  CL3_Verify_Inductives_PositivityInv_2 CL3_Verify_Inductives_PositivityInv_3 CL3_Model_Inductives_RunEnv_1
  CL3_Model_Inductives_RunEnv_2 CL3_Model_Inductives_RunEnv_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockConstants_names_mem  Model_Inductives_BlockRunFacts.lean:31 *)
Theorem CL_Model_blockConstants_names_mem:
  !(nPd:num) (block:CL_ConstantInfo list) (p0:CL_BlockShape).
    CL_readBlock nPd block = CL_Except_ok p0 ==>
    (!(n:CL_Name).
       MEM n (MAP (\(x:CL_ConstantInfo). CL_ConstantInfo_name x) (CL_blockConstants p0)) ==>
       (?(b:CL_ConstantInfo). MEM b block /\ CL_ConstantInfo_name b = n))
Proof
  rpt gen_tac >> strip_tac >> drule CL_readBlock_names >> strip_tac >>
  ONCE_REWRITE_TAC [CL_Cached_blockConstants_names] >>
  simp [MEM_APPEND, MEM_MAP] >>
  rpt strip_tac >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.Model.find?_none_of_append  Model_Inductives_BlockRunFacts.lean:48 *)
Theorem CL_Model_findQ_none_of_append:
  !(env:CL_Env) (env':CL_Env) (new:CL_ConstantInfo list).
    env'.consts = new ++ env.consts ==>
    (!(n:CL_Name). CL_Env_findQ env' n = NONE ==> CL_Env_findQ env n = NONE)
Proof
  simp [CL_Env_findQ_def] >> rpt gen_tac >> disch_then SUBST1_TAC >>
  Induct_on `new` >> simp [FIND_thm] >> rw [] >> gvs []
QED

Theorem blockRun_rec_name_fresh[local]:
  CL_genRecCheck_CheckM (CL_fueledOps mode FF) (CL_mkFEnv env)
    p nested params tbl rd majors block = CL_Except_ok out ==>
  !rc. MEM rc p.recs ==> CL_Env_findQ env rc.cvR.name = NONE
Proof
  strip_tac >>
  mp_tac (MATCH_MP (SPECL [``mode:CL_CheckMode``, ``CL_mkFEnv env``]
    CL_Cached_genRecCheck_outCv) CL_FEnv_ok_mkFEnv) >>
  disch_then drule >> strip_tac >>
  gen_tac >> simp [MEM_EL] >> strip_tac >> rename1 `i < LENGTH p.recs` >>
  `i < LENGTH out` by fs [] >>
  `oEL i p.recs = SOME rc /\ oEL i out = SOME (EL i out)` by simp [oEL_THM] >>
  `(FST (EL i out)).name = rc.cvR.name` by
    (qpat_x_assum `!i rc oo. _` (qspecl_then [`i`, `rc`, `EL i out`] mp_tac) >>
     impl_tac >- simp [] >> impl_tac >- simp [] >>
     disch_then (mp_tac o AP_TERM ``\(cv:CL_ConstantVal). cv.name``) >> simp []) >>
  drule CL_genRecCheck_out_fresh >>
  disch_then (qspec_then `EL i out` mp_tac) >>
  impl_tac >- (simp [MEM_EL] >> qexists_tac `i` >> simp []) >> metis_tac []
QED

(* Lean: ConLeche.Model.blockRun_fresh  Model_Inductives_BlockRunFacts.lean:60 *)
Theorem CL_Model_blockRun_fresh:
  !(FF:num) (env:CL_Env) (env2:CL_Env) (block:CL_ConstantInfo list) (p0:CL_BlockShape).
    (!(m:CL_MemberShape). MEM m p0.members ==> m.declared = m.cvT) ==>
    CL_Semantics_BlockRun FF env block p0 env2 ==>
    (!(n:CL_Name).
       MEM n (MAP (\(x:CL_ConstantInfo). CL_ConstantInfo_name x) (CL_blockConstants p0)) ==>
       CL_Env_findQ env n = NONE)
Proof
  rpt gen_tac >> simp [CL_Semantics_BlockRun_def] >> rpt strip_tac >>
  qabbrev_tac `p = (<| members := ms; recs := p0.recs; nP := p0.nP;
    elim := p0.elim; resSort := p0.resSort; large := p0.large;
    isProp := p0.isProp |> : CL_BlockShape)` >>
  fs [CL_Semantics_DeclBlockRun_def, CL_checkBlockRec_CheckM_def] >>
  rpt (qpat_x_assum `?x. _` strip_assume_tac) >>
  drule CL_checkBlockInds_shape >> strip_tac >>
  drule_all CL_reduceMembers_inv >> strip_tac >>
  `p.members = ms /\ p1.members = ms /\ p1.recs = p0.recs` by
    fs [CL_BlockShape_withSort_def, Abbr `p`] >>
  qpat_x_assum `p.members = _ :: _` kall_tac >>
  `!n. CL_Env_findQ env1 n = NONE ==> CL_Env_findQ env n = NONE` by
    (qpat_x_assum `env1 = CL_consBlockInds _ _ _ _ _`
      (fn th => ACCEPT_TAC (MATCH_MP CL_Model_findQ_none_of_append
        (SIMP_RULE (srw_ss()) [CL_consBlockInds_consts']
          (AP_TERM ``\(e:CL_Env). e.consts`` th))))) >>
  `!n. CL_Env_findQ (CL_consBlockCtors p1.nP (CL_BlockShape_ctorGroups p1) env1) n = NONE ==>
       CL_Env_findQ env1 n = NONE` by
    (qspecl_then [`p1.nP`, `CL_BlockShape_ctorGroups p1`, `env1`]
       (ACCEPT_TAC o MATCH_MP CL_Model_findQ_none_of_append)
       CL_Model_consBlockCtors_consts) >>
  qpat_x_assum `MEM n (MAP _ (CL_blockConstants _))` mp_tac >>
  ONCE_REWRITE_TAC [CL_Cached_blockConstants_names] >>
  simp [MEM_APPEND, MEM_MAP] >> strip_tac
  >- (rename1 `MEM m p0.members` >>
      `n = m.cvT.name` by metis_tac [] >>
      `MEM n (MAP (\(x:CL_MemberShape). x.cvT.name) p0.members)` by
        (simp [MEM_MAP] >> metis_tac []) >>
      `MEM n (MAP (\(x:CL_MemberShape). x.cvT.name) ms)` by metis_tac [] >>
      drule CL_Semantics_checkBlockInds_fresh >>
      fs [CL_BlockShape_formers_def, MEM_MAP] >> metis_tac [])
  >- (fs [CL_BlockShape_allCtors_def, MEM_FLAT] >>
      drule CL_checkBlockCtors_fresh >> metis_tac [])
  >- (drule blockRun_rec_name_fresh >> metis_tac [])
QED

(* Lean: ConLeche.Model.natFacts_block  Model_Inductives_BlockRunFacts.lean:115 *)
Theorem CL_Model_natFacts_block:
  !(FF:num) (env:CL_Env) (env2:CL_Env) (block:CL_ConstantInfo list) (nPd:num) (p0:CL_BlockShape).
    CL_Model_NatFacts env ==>
    CL_readBlock nPd block = CL_Except_ok p0 ==>
    (!(c:CL_ConstantInfo). MEM c block ==> ~MEM (CL_ConstantInfo_name c) CL_reservedBasisNames) ==>
    CL_Semantics_BlockRun FF env block p0 env2 ==>
    CL_Model_NatFacts env2
Proof
  rpt strip_tac >>
  `env2 = CL_Env_pushDelta env (CL_blockConstants p0)
    (CL_Option_getD (CL_blockTables p0 p0.members) [])` by
    metis_tac [CL_readBlock_declared, CL_Semantics_blockRun_env] >>
  `env2.consts = REVERSE (CL_blockConstants p0) ++ env.consts` by
    simp [CL_Env_pushDelta_def] >>
  `!c. MEM c (REVERSE (CL_blockConstants p0)) ==> ~MEM (CL_ConstantInfo_name c) CL_reservedBasisNames` by
    (simp [MEM_REVERSE] >> rpt strip_tac >>
     `MEM (CL_ConstantInfo_name c) (MAP CL_ConstantInfo_name (CL_blockConstants p0))` by
       (simp [MEM_MAP] >> metis_tac []) >>
     drule_then (qspec_then `CL_ConstantInfo_name c` mp_tac) CL_Model_blockConstants_names_mem >>
     simp [] >> metis_tac []) >>
  mp_tac (SPECL [``env:CL_Env``, ``env2:CL_Env``,
    ``REVERSE (CL_blockConstants p0)``] CL_Model_NatFacts_append) >>
  asm_rewrite_tac [] >> metis_tac [CL_Model_nat_names_of_unreserved]
QED
